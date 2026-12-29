(ns recognitum.define.clauses
  "What every defining macro reads alike:

  - what a definition's symbols name: [[resolve-var]], [[kind-of]], [[checks-marker?]],
    [[id-of]];
  - one clause of checks, with its concerns, `:override` and docstring: [[parse-clause]];
  - a body's reads of sources, written through `recognitum.record.probe/sourced`:
    [[sourced-reads]];
  - the refusals that every defining form shares: [[place-meta!]], [[topo-check!]],
    [[refuse-duplicates!]];
  - whether a keyword is a concern's id: [[concern-id?]].

  Each function returns a form or data, or throws the refusal of a definition. Hidden: the
  grammar of a clause's metadata and the remedies that its refusals write."
  (:require
   [clojure.string :as str]
   [recognitum.body :as body :refer [fail!]]
   [recognitum.record.probe :as probe]))

;;; ------------------------------------------------------------------ reads of sources

(defn sourced-reads
  "`form`, a body's `:form` as [[recognitum.body/analyze]] returns it, with the source of each
  `(&fetch src k)` and `(&fetch-each src ks)` written as `(recognitum.record.probe/sourced src)`,
  so that a probe's overrides answer in the source's place. A quoted form or a record literal is
  data and stays as it is."
  [form]
  (cond (seq? form)
        (let [h (first form)
              out (cond (= 'quote h) form
                        (contains? '#{&fetch &fetch-each} h)
                        (let [[_ src k] form]
                          (list h (list `probe/sourced (sourced-reads src)) (sourced-reads k)))
                        :else (apply list (map sourced-reads form)))]
          (if (and (meta form) (not (identical? out form))) (with-meta out (meta form)) out))
        (map-entry? form) (mapv sourced-reads form)
        (record? form) form
        (coll? form) (into (empty form) (map sourced-reads) form)
        :else form))

;;; ------------------------------------------------------------------ names

(defn resolve-var [s] (try (let [v (resolve s)] (when (var? v) v)) (catch Exception _ nil)))

(defn kind-of [v] (when (var? v) (let [x @v] (when (map? x) (:recognitum/kind x)))))

(defn checks-marker?
  "Whether `s` is a symbol that resolves to the var named by `marker`, the var that starts a
  section of own checks (`rec/checks`)."
  [marker s]
  (and (symbol? s) (= marker (some-> (resolve-var s) symbol))))

(defn id-of [nm] (keyword (str *ns*) (str nm)))

(defn- named-var
  "The var that the name of keyword `k` resolves to in the keyword's namespace, or nil."
  [k]
  (when-let [n (find-ns (symbol (namespace k)))]
    (let [v (ns-resolve n (symbol (name k)))]
      (when (var? v) v))))

(defn- concern-var
  "The concern var whose id is keyword `k`, or nil: the var that `rec/defconcern` defined under
  the keyword's name, in the keyword's namespace."
  [k]
  (when-let [v (named-var k)]
    (when (and (:recognitum/concern (meta v)) (= k (keyword (symbol v)))) v)))

(defn- symbol-concern
  "The id of the concern that symbol `s` names, where `s` resolves to a var that `rec/defconcern`
  defined; nil where `s` names no concern."
  [s]
  (when-let [v (resolve-var s)]
    (when (:recognitum/concern (meta v)) (keyword (symbol v)))))

(defn words [xs] (str/join " " xs))

;;; ------------------------------------------------------------------ clauses

(defn concern-id?
  "Whether `x` is a keyword that is the id of a concern that `rec/defconcern` defined."
  [x]
  (boolean (and (qualified-keyword? x) (concern-var x))))

(def ^:private reader-meta #{:line :column :end-line :end-column :file :source})

(defn- user-meta
  "The metadata written on `x`: what the reader adds (`:line` and the like) left out."
  [x]
  (apply dissoc (meta x) reader-meta))

(defn- show-key
  "Keyword `k` as written in this namespace: `::name` where it is of this namespace,
  `::alias/name` where an alias of this namespace names its namespace, else in full."
  [k]
  (let [kns (namespace k)
        alias (when (and kns (not= kns (str *ns*)))
                (first (sort (for [[a n] (ns-aliases *ns*) :when (= kns (str (ns-name n)))] (str a)))))]
    (cond (= kns (str *ns*)) (str "::" (name k))
          alias (str "::" alias "/" (name k))
          :else (str k))))

(defn- show-form
  "`x` as written in this namespace: its keywords as [[show-key]] writes them, a set's members
  sorted as text."
  [x]
  (cond (keyword? x) (show-key x)
        (set? x) (str "#{" (words (sort (map show-form x))) "}")
        (vector? x) (str "[" (words (map show-form x)) "]")
        (map? x) (str "{" (str/join ", " (for [[k v] x] (str (show-form k) " " (show-form v)))) "}")
        (seq? x) (str "(" (words (map show-form x)) ")")
        :else (pr-str x)))

(defn- show-entry
  "Metadata entry `[k v]` as written: `^:k` or `^::k` where `v` is true, else `^{k v}`."
  [[k v]]
  (if (and (keyword? k) (true? v))
    (str "^" (show-key k))
    (str "^{" (show-form k) " " (show-form v) "}")))

(def ^:private input-remedy
  "an input clause takes no concern and no :override")

(defn- key-concern
  "What metadata key `k` names: `[:id k]` where `k` is a concern's id; `[:not-id v]` where `k` is
  no concern's id but its name resolves, in its namespace, to the concern var `v`, as `::c` does
  in a namespace that refers the concern `c` of another; nil otherwise."
  [k]
  (when (qualified-keyword? k)
    (if (concern-var k)
      [:id k]
      (when-let [v (named-var k)]
        (when (:recognitum/concern (meta v)) [:not-id v])))))

(defn- read-entries
  "The entries of metadata map `m` that are read on a check's clause or its name: `:concerns`,
  `:override`, and each key that is a concern's id."
  [m]
  (filter (fn [[k _]] (or (contains? #{:concerns :override} k) (= :id (first (key-concern k))))) m))

(defn place-meta!
  "Refuses, on `x`, a place where a check's concerns are not read (a clause's waits, a section's
  head, an input clause or its name), the metadata that is read only on a check's clause or its
  name: `:concerns`, `:override`, and a concern's id. Every other key is ignored.
  `place` describes `x` in the message; `nm`, where given, names the clause in the remedy. With
  `:input-of` in `ctx`, the remedy is an input clause's."
  ([ctx place x] (place-meta! ctx place x nil))
  ([ctx place x nm]
   (when-let [es (seq (read-entries (user-meta x)))]
     (let [shown (words (map show-entry es))]
       (fail! ctx (str shown " on " place ": "
                       (if (:input-of ctx)
                         input-remedy
                         (str "a check's concerns and :override are read on its clause or on its name, as in "
                              shown " (" (or nm "name") " [waits] body)"))))))))

(defn- not-the-id!
  "Refuses keyword `k`, written for a concern on clause `nm`: `k` is not a concern's id, but its
  name resolves, in its namespace, to the concern var `v`, which a namespace other than `k`'s
  defines. With `key?`, `k` is a metadata key; else an element of `:concerns`. The message gives
  the right spellings of the concern."
  [ctx nm k v key?]
  (let [id (keyword (symbol v))
        short (symbol (name k))
        sym (if (= v (resolve-var short)) short (symbol v))]
    (fail! ctx (str (if key? (str "^" (show-key k) " on ") (str (show-key k) " in the :concerns of ")) nm
                    " is not the id of a concern: " short
                    (if (= (namespace k) (str *ns*)) " here" (str " in " (namespace k)))
                    " is the concern " (symbol v) ", whose id is " id ". Write "
                    (if key? (str "^" id " or ^{:concerns #{" sym "}}") (str sym " or " id))))))

(defn- concern-of
  "The id of the concern that `x`, an element of the `:concerns` of clause `nm`, names: a symbol
  names the concern whose var it resolves to, a keyword the concern whose id it is. Refuses an
  element that names no concern."
  [ctx nm x]
  (let [in (str " in the :concerns of " nm)]
    (cond (concern-id? x) x
          (keyword? x)
          (let [v (when (qualified-keyword? x) (named-var x))]
            (if (and v (:recognitum/concern (meta v)))
              (not-the-id! ctx nm x v false)
              (fail! ctx (str (show-key x) in " names no concern that rec/defconcern defines:"
                              " a keyword there is a concern's id"))))
          (symbol? x)
          (or (symbol-concern x)
              (fail! ctx (str x in " is not a concern: a symbol there names a var that rec/defconcern defines")))
          :else
          (fail! ctx (str (pr-str x) in " is not a concern: a concern is written as its symbol or its id")))))

(defn- concerns-value
  "The ids of the concerns that `x`, the value of `:concerns` written on `place` of clause `nm`,
  names: one concern, or a collection of them other than a map, deduplicated. nil names none.
  Refuses a map."
  [ctx place nm x]
  (cond (nil? x) #{}
        (map? x)
        (let [ks (keys x)]
          (fail! ctx (str (show-entry [:concerns x]) " on " place ": the value of :concerns is a concern or a"
                          " collection of concerns other than a map"
                          (when (and (seq ks) (every? #(or (symbol? %) (keyword? %)) ks))
                            (str ", as in ^{:concerns " (show-form (set ks)) "}")))))
        (coll? x) (set (map #(concern-of ctx nm %) x))
        :else #{(concern-of ctx nm x)}))

(defn- place-concerns
  "What metadata map `m`, written on `place`, the clause `nm` or its name, gives the check:
  `{:concerns #{id} :override? bool}`. A key that is a concern's id gives that concern where its
  value is truthy; `:override` marks an override where it is truthy."
  [ctx place nm m]
  (let [keyed (doall (for [[k v] m
                           :let [[kind x] (key-concern k)]
                           :when kind]
                       (if (= :not-id kind) (not-the-id! ctx nm k x true) (when v k))))]
    {:concerns (into (if (contains? m :concerns) (concerns-value ctx place nm (:concerns m)) #{})
                     (remove nil?) keyed)
     :override? (boolean (:override m))}))

(defn- refuse-twice!
  "Refuses clause `nm`, whose metadata is `on-clause` and whose name's is `on-name`, where both
  places write one key read on a check's clause, or each place writes a concern, by `:concerns`
  or by a concern's id, whatever the values."
  [ctx nm on-clause on-name]
  (when-let [k (some (fn [[k _]] (when (contains? on-name k) k)) (read-entries on-clause))]
    (fail! ctx (str (show-key k) " is written on both the clause " nm " and its name: write it in one place")))
  (let [concern-entries (fn [m] (seq (remove #(= :override (key %)) (read-entries m))))
        on-c (concern-entries on-clause)
        on-n (concern-entries on-name)]
    (when (and on-c on-n)
      (fail! ctx (str "the concerns of " nm " are written on both the clause, as " (words (map show-entry on-c))
                      ", and its name, as " (words (map show-entry on-n)) ": write them in one place")))))

(defn parse-clause
  "Parses `clause`, `(name [waits] \"doc\"? body...)`. A check's concerns and `:override` are
  metadata on the clause or on its name:

  - `:concerns`, one concern or a collection of them other than a map, each written as its
    symbol or its id;
  - `:override`, true where the clause replaces a check of a bound bundle;
  - a concern's id as a key, `^::concern`, which gives the check that concern where its value is
    truthy.

  A check's concerns are written in one place, the clause or its name; there the two spellings
  add up. `:override` may sit in either place. Every other key is ignored. Returns `{:name
  :waits :doc :concerns :override? :line :body}`: `:concerns` holds the ids of every concern
  named; `:body` is one form, and a body of several forms is wrapped in `do`.

  Refuses:

  - a clause of another shape, and a clause with no body;
  - a map as the value of `:concerns`, and a concern written there or as a key that names no
    concern;
  - a key written on both the clause and its name, and a concern written on each, whatever the
    values;
  - `:concerns`, `:override` or a concern's key on the waits.

  Every form after the waits but a docstring is the body's.

  With `:input-of` in `ctx`, the clause binds an input of that bundle: it takes none of those
  keys, on itself, its name or its waits, and a body of one form is the input's value, whatever
  that form is."
  [ctx clause]
  (let [ctx (assoc ctx :line (:line (meta clause)))]
    (when-not (and (seq? clause) (symbol? (first clause)) (vector? (second clause)))
      (fail! ctx (str "a clause is (name [waits] \"doc\"? body): " (pr-str clause))))
    (let [[nm waits & more] clause
          input (:input-of ctx)
          what (if input (str "input clause " nm " of " input) nm)
          {:keys [concerns override?]}
          (if input
            (do (place-meta! ctx what clause)
                (place-meta! ctx (str "the name of " what) nm)
                (place-meta! ctx (str "the waits of " what) waits)
                {:concerns #{} :override? false})
            (let [on-clause (user-meta clause)
                  on-name (user-meta nm)
                  _ (refuse-twice! ctx nm on-clause on-name)
                  _ (place-meta! ctx (str "the waits of " nm) waits nm)
                  a (place-concerns ctx (str "the clause " nm) nm on-clause)
                  b (place-concerns ctx (str "the name of " nm) nm on-name)]
              {:concerns (into (:concerns a) (:concerns b))
               :override? (or (:override? a) (:override? b))}))
          [doc body] (if (and (string? (first more)) (next more)) [(first more) (rest more)] [nil more])]
      (when (empty? body) (fail! ctx (str nm " has no body")))
      ;; The name, which may become a var's, keeps none of the metadata written on it.
      {:name (with-meta nm nil) :waits waits :doc doc :concerns concerns :override? override? :line (:line (meta clause))
       :body (if (next body) (cons 'do body) (first body))})))

(defn topo-check!
  "Refuses waits that form a cycle among the checks `ids`; `waits-of` gives the ids that a check
  waits on. `read-wait?`, given a check and a check that it waits on, says whether the wait comes
  from a read rather than from the check's wait vector; where one does, the message says so."
  ([ctx ids waits-of] (topo-check! ctx ids waits-of (constantly false)))
  ([ctx ids waits-of read-wait?]
   (let [state (atom {})]
     (letfn [(visit [id path]
               (case (@state id)
                 :done nil
                 :active (let [ring (conj (subvec path (.indexOf ^java.util.List path id)) id)]
                           (fail! ctx (str "the waits form a cycle: " (str/join " -> " ring)
                                           (when (some (fn [[a b]] (read-wait? a b)) (partition 2 1 ring))
                                             " (a check waits on the shape checks of the fields it reads)"))))
                 (do (swap! state assoc id :active)
                     (doseq [w (waits-of id)] (visit w (conj path id)))
                     (swap! state assoc id :done))))]
       (doseq [id ids] (visit id []))))))

(defn refuse-duplicates! [ctx what names]
  (when-let [d (first (for [[n c] (frequencies names) :when (> c 1)] n))]
    (fail! ctx (str "two " what " are named " d))))
