(ns hooks.recognitum
  "clj-kondo hooks for recognitum's defining macros.
  Each defining hook rewrites its form into plain Clojure that clj-kondo
  analyzes: names become vars or locals, fields become fn parameters, waits and
  concerns become symbol usages. Each check body is wrapped in a call of
  recognitum.core/checks, which the hook on rec/fetch, rec/fetch-each,
  rec/extant? and rec/when-extant finds on the call stack. Bundle shapes, which
  bundle checks have a docstring, and concerns travel between namespaces as
  private marker vars, visible to other hooks through api/ns-analysis (the cache)
  or, within one run, through `registry`.

  A hook sees one form at a time. What a bundle's checks wait on is in its
  defchecks form, which records it in `registry` for this run; a bundle defined
  in another namespace is known by its names alone (the cache), so a cycle
  through what its checks wait on is left to the macros. The cycles reported are
  those of the waits the forms list and the gates the bindings name; check
  bodies are not read for cycles."
  (:require [clj-kondo.hooks-api :as api]
            [clojure.set :as set]
            [clojure.string :as str]))

;; ---------------------------------------------------------------- helpers

(defn- sym [node]
  (when (api/token-node? node)
    (let [v (api/sexpr node)] (when (symbol? v) v))))

(defn- resolved [node]
  (when-let [s (sym node)] (api/resolve {:name s})))

(defn- rec? [node names]
  (let [r (resolved node)]
    (and (= 'recognitum.core (:ns r)) (contains? names (:name r)))))

(def ^:dynamic *pin*
  "Location for generated nodes: zero width at the form's opening paren, marked
  derived. Without it clj-kondo gives them the span of a neighbouring form, and
  clojure-lsp then finds them under the cursor anywhere in that span."
  nil)

(defn- pin-of [node]
  (let [{:keys [row col]} (meta node)]
    {:row row :col col :end-row row :end-col col
     :derived-location true :derived-name-location true}))

(defn- pinned [n] (if *pin* (with-meta n *pin*) n))
(defn- tok [s] (pinned (api/token-node s)))
(defn- lst [& xs] (pinned (api/list-node (vec xs))))
(defn- vct [xs] (pinned (api/vector-node (vec xs))))
(defn- fresh "A pinned copy of a symbol node." [node] (tok (api/sexpr node)))
(defn- at "A symbol token at node's location." [s node] (with-meta (api/token-node s) (meta node)))
(defn- bare "node without its reader metadata." [node] (assoc node :meta nil))
(defn- string-of
  "A pinned string node whose value is s. A string node holds source text, so s is written
  escaped, as a reader would read it."
  [s]
  (let [src (pr-str s)] (pinned (api/string-node (subs src 1 (dec (count src)))))))

(defn- finding! [node type msg]
  (api/reg-finding! (assoc (meta node) :type type :message msg)))

(defn- in-body
  "A check body's forms, wrapped in the marker call that body-read looks for."
  [forms]
  (apply lst (tok 'recognitum.core/checks) forms))

(defn- in-check-body? []
  (some #(and (= 'recognitum.core (:ns %)) (= 'checks (:name %))) (api/callstack)))

;; ------------------------------------------- shapes and concerns, by name

(def ^:private input-mark "--rec-input--")
(def ^:private check-mark "--rec-check--")
(def ^:private inputs-unknown "--rec-inputs-unknown")
(def ^:private concern-mark "--rec-concern")
(def ^:private doc-mark "--rec-doc--")

(defonce ^{:doc "[ns name] -> {:inputs #{} :checks #{} :waits {} :docs {} :documented #{}} for a
  bundle, with each check's waits among the bundle's checks, the docstrings of the checks that
  have one where the text is known, and the checks known to have one where it is not;
  {:concern true} for a concern, {:check true} for a bundle check, {:checks-unknown true} for a
  copy written with no map; filled in this run."}
  registry (atom {}))

(defn- documented
  "The checks of a bundle's shape that have a docstring."
  [{:keys [docs documented]}]
  (into (set (keys docs)) documented))

(defn- markers [bundle {:keys [inputs checks] :as shape}]
  (concat (when (nil? inputs) [(symbol (str bundle inputs-unknown))])
          (for [i inputs] (symbol (str bundle input-mark i)))
          (for [c checks] (symbol (str bundle check-mark c)))
          (for [c (documented shape)] (symbol (str bundle doc-mark c)))))

(defn- marker-defs [ms]
  (concat (for [m ms] (lst (tok 'defn-) (tok m) (vct []) (tok nil)))
          [(vct (map tok ms))]))       ; used, so not reported unused

(defn- cached-names [ns] (set (keys (get (api/ns-analysis ns) :clj))))

(defn- shape-from-cache [ns bundle]
  (let [names (cached-names ns)
        pick (fn [mark] (let [p (str bundle mark)]
                          (set (for [n names :let [s (str n)] :when (str/starts-with? s p)]
                                 (symbol (subs s (count p)))))))
        shape {:inputs (when-not (names (symbol (str bundle inputs-unknown)))
                         (pick input-mark))
               :checks (pick check-mark)
               :documented (pick doc-mark)}]
    (when (or (seq (:inputs shape)) (seq (:checks shape))) shape)))

(defn- bundle-shape
  "The shape of the bundle named by node, or nil when it cannot be seen."
  [node]
  (when-let [{:keys [ns name]} (resolved node)]
    (let [r (get @registry [ns name])]
      (if (:checks r) r (shape-from-cache ns name)))))

(defn- concern-status
  "For a resolved {:ns :name}: :concern, :not-a-concern (a var that no defconcern defines), or
  nil (cannot say)."
  [{:keys [ns name]}]
  (let [r (get @registry [ns name])
        cached (cached-names ns)]
    (cond (:concern r) :concern
          (cached (symbol (str name concern-mark))) :concern
          r :not-a-concern
          (cached name) :not-a-concern)))

;; ------------------------------------------------------------ body rules

(def ^:private fetches '#{fetch fetch-each})
(def ^:private body-reads '#{fetch fetch-each extant? when-extant})

(def ^:private reserved
  "Symbol -> what a user writes in its place: the heads the macros write for a field read and
  for the read forms, which the check engine binds, and the read forms of earlier versions.
  The macros refuse a check body that writes one."
  '{&field                       "the field's name"
    &fetch                       "(rec/fetch ...)"
    &fetch-each                  "(rec/fetch-each ...)"
    &extant?                     "(rec/extant? ...)"
    recognitum.checks/fetch      "(rec/fetch ...)"
    recognitum.checks/fetch-each "(rec/fetch-each ...)"
    recognitum.checks/extant?    "(rec/extant? ...)"})

(defn- reserved-finding!
  "Report node when it is a symbol the check engine reserves, as the macros refuse it."
  [node]
  (when-let [s (sym node)]
    (when-let [m (or (reserved s) (reserved (symbol (name s))))]
      (finding! node :recognitum/engine-read-form
                (if (and (namespace s) (reserved s))
                  (str s " is the check engine's read form, not part of the API: write " m)
                  (str s " is a name the check engine reserves for its reads: a check body may"
                       " not write it, as a call, a value, a local or a var. To read, write " m))))))

(defn- read?
  "Whether node names one of the body macros in `names`."
  [node names]
  (rec? node names))

(defn- core-head
  "The name of the clojure.core var that heads a list node, or nil."
  [node]
  (when (= :list (api/tag node))
    (let [r (resolved (first (:children node)))]
      (when (= 'clojure.core (:ns r)) (:name r)))))

(def ^:private fn-forms
  "The clojure.core forms whose arguments all run inside a fn the form builds."
  '#{fn fn* lazy-seq lazy-cat delay future bound-fn dosync sync reify})

(defn- in-fn-child?
  "Whether the i-th child of a list headed by clojure.core's `head` runs inside a fn the form
  builds. A letfn's fns are in its binding vector, and its body is outside them; with-redefs
  and with-bindings take their bindings outside the fn that runs the body."
  [head i]
  (cond (fn-forms head) (pos? i)
        (= 'letfn head) (= 1 i)
        ('#{with-redefs with-bindings} head) (> i 1)
        :else false))

(defn- check-body!
  "Report rec/fetch as a value, inside a fn the body builds or inside locking,
  rec/extant? or rec/when-extant on a required field, and a symbol the check engine
  reserves. Quoted forms are data, and are not read."
  [node required in-fn? in-lock?]
  (let [kids (:children node)
        head (core-head node)]
    (cond
      (or (= :quote (api/tag node))
          (and (= :list (api/tag node)) (= 'quote (sym (first kids)))))
      nil

      (sym node)
      (do (reserved-finding! node)
          (when (read? node fetches)
            (finding! node :recognitum/fetch-as-value
                      "rec/fetch is a macro: use it only in call position")))
      (= :fn (api/tag node))                       ; #(...): its children are the call
      (check-body! (with-meta (api/list-node kids) (meta node)) required true in-lock?)

      (and (= :list (api/tag node)) (read? (first kids) fetches))
      (do (cond in-fn?
                (finding! node :recognitum/fetch-in-fn
                          "rec/fetch inside a fn the check body builds: it runs outside the check")
                in-lock?
                (finding! node :recognitum/fetch-in-locking
                          "rec/fetch inside locking: a read may wait, and would hold the lock"))
          (doseq [k (rest kids)] (check-body! k required in-fn? in-lock?)))

      (and (= :list (api/tag node)) (read? (first kids) '#{extant? when-extant}))
      (let [f (second kids)]
        (when (contains? required (sym f))
          (finding! f :recognitum/extant-on-required
                    (str (sym f) " is a required field: it is always extant")))
        (doseq [k (rest kids)] (check-body! k required in-fn? in-lock?)))

      (and (= 'for head) (= :vector (api/tag (second kids))))
      ;; (for [x coll ...] body): only the first collection is read outside the fn
      (do (doseq [[i k] (map-indexed vector (:children (second kids)))]
            (check-body! k required (or in-fn? (not= 1 i)) in-lock?))
          (doseq [k (drop 2 kids)] (check-body! k required true in-lock?)))

      kids
      (let [in-lock? (or in-lock? (= 'locking head))]
        (doseq [[i k] (map-indexed vector kids)]
          (check-body! k required (or in-fn? (in-fn-child? head i)) in-lock?))))))

(defn body-read
  "rec/fetch, rec/fetch-each, rec/extant? and rec/when-extant throw at expansion
  outside a check body. The call is left as it is, so it navigates to the macro."
  [{:keys [node]}]
  (when-not (in-check-body?)
    (let [op (first (:children node))]
      (finding! node :recognitum/read-outside-body
                (str "rec/" (name (sym op)) " is allowed only inside a check body"))))
  nil)

;; ----------------------------------------------------------- clause parse

(defn- clause-parts
  "(name [waits] \"doc\"? body...)."
  [clause]
  (let [[nm waits & more] (:children clause)
        doc (when (and (api/string-node? (first more)) (next more)) (first more))]
    {:name nm :waits (when (= :vector (api/tag waits)) (:children waits)) :waits-node waits
     :doc doc :body (if doc (rest more) more) :node clause}))

(defn- def-of
  "`(def nm doc nil)`, or `(def nm nil)` without a docstring."
  [nm doc]
  (if doc (lst (tok 'def) nm doc (tok nil)) (lst (tok 'def) nm (tok nil))))

(defn- doc-split
  "A defining form's children after its name as [docstring-or-nil the rest]."
  [nodes]
  (if (api/string-node? (first nodes)) [(first nodes) (rest nodes)] [nil nodes]))

(defn- meta-entries
  "[key-node value-node] pairs of a node's reader metadata; ^:k gives [k nil]."
  [node]
  (for [m (:meta node)
        [k v] (if (api/map-node? m) (partition 2 (:children m)) [[m nil]])
        :when (api/keyword-node? k)]
    [k v]))

(def ^:private input-remedy
  "an input clause takes no concern and no :override")

(def ^:dynamic *lang*
  "The language of the lint of the form at hand: :clj, or :cljs in a .cljc file's second pass."
  nil)

(def ^:dynamic *lint-file*
  "The file of the lint of the form at hand."
  nil)

(defn- referred-elsewhere
  "For ::c, written in namespace ns: the var {:ns :name} that c resolves to through the ns form,
  where it is of another namespace and ns defines no concern c. The macros, which run on the
  JVM, refuse such a keyword for a concern: it is a keyword of ns, and the var's id is of the
  var's namespace."
  [ns c]
  (when (not= :cljs *lang*)
    (let [r (api/resolve {:name c})]
      (when (and r (:ns r) (not= ns (:ns r)) (not (:concern (get @registry [ns c]))))
        r))))

(defn- full-keyword
  "The keyword a keyword node reads as in namespace ns."
  [ns node]
  (let [kw (:k node)]
    (cond (not (:namespaced? node)) kw
          (namespace kw) (if-let [r (api/resolve {:name (symbol (namespace kw) (name kw))})]
                           (keyword (str (:ns r)) (name kw))
                           kw)
          :else (keyword (str ns) (name kw)))))

(defn- show-flag
  "A node as the macros write it: a keyword of namespace ns as ::name, any other keyword as
  written; a set with its members in the order of their text."
  [ns node]
  (cond (api/keyword-node? node)
        (let [full (full-keyword ns node)]
          (if (= (str ns) (namespace full)) (str "::" (name full)) (str node)))
        (= :set (api/tag node)) (str "#{" (str/join " " (sort (map #(show-flag ns %) (:children node)))) "}")
        :else (str node)))

(defn- concern-id-node?
  "Whether node is a keyword that is the id of a concern this lint knows."
  [ns node]
  (boolean (when (api/keyword-node? node)
             (let [k (full-keyword ns node)]
               (when (namespace k)
                 (= :concern (concern-status {:ns (symbol (namespace k)) :name (symbol (name k))})))))))

;; ------------------------------------------- what a file defines, in order

(defonce ^{:doc "[file lang] -> {:at [row col] :concerns #{name} :types {name [type what]}}: the
  concerns and the types' fields and checks defined so far in the lint of the file, in its order.
  A form at or before :at starts a new lint of the file."}
  files (atom {}))

(defn- in-order!
  "The state of the file at hand, emptied where node starts a new lint of it."
  [node]
  (let [{:keys [row col]} (meta node)
        k [*lint-file* *lang*]]
    (get (swap! files (fn [m]
                        (let [s (get m k)]
                          (assoc m k (if (and s (pos? (compare [row col] (:at s))))
                                       (assoc s :at [row col])
                                       {:at [row col] :concerns #{} :types {}})))))
         k)))

(defn- file-concerns
  "The names of the concerns that namespace n defines, as this lint can see them: for the
  namespace at hand, ns, those its file defines before node; for another, those this run saw or
  the cache holds."
  [ns n state]
  (if (= n ns)
    (:concerns state)
    (into (set (for [[[rn c] v] @registry :when (and (= rn n) (:concern v))] c))
          (for [s (cached-names n)
                :let [t (str s)]
                :when (str/ends-with? t concern-mark)]
            (symbol (subs t 0 (- (count t) (count concern-mark))))))))

;; ------------------------------------------- a clause's concerns, as metadata

(defn- falsy? [v] (and v (api/token-node? v) (contains? #{false nil} (api/sexpr v))))

(defn- key-kind
  "What a metadata key node names in namespace ns: [:read k] for :concerns and :override;
  [:id k] for a concern's id this lint knows; [:not-id r] for ::c where c resolves to r, a
  concern of another namespace; [:other k] for any other qualified keyword; nil otherwise."
  [ns k]
  (let [kw (:k k)]
    (cond (contains? #{:concerns :override} kw) [:read kw]
          (not (or (:namespaced? k) (namespace kw))) nil
          (concern-id-node? ns k) [:id (full-keyword ns k)]
          :else (let [r (when (and (:namespaced? k) (not (namespace kw)))
                          (referred-elsewhere ns (symbol (name kw))))]
                  (cond (nil? r) [:other (full-keyword ns k)]
                        (= :concern (concern-status r)) [:not-id r]
                        ;; ::c where c is a var of another namespace this lint cannot judge
                        (nil? (concern-status r)) nil
                        :else [:other (full-keyword ns k)])))))

(defn- read-entries
  "The metadata entries of node that the macros read on a check's clause or its name, with their
  kind: [kind key-node value-node]."
  [ns node]
  (for [[k v] (meta-entries node)
        :let [[kind] (key-kind ns k)]
        :when (contains? #{:read :id} kind)]
    [kind k v]))

(defn- show-value
  "A metadata value node as the macros write it."
  [ns node]
  (if (contains? #{:set :vector :list} (api/tag node))
    (let [kids (map #(show-flag ns %) (:children node))]
      (case (api/tag node)
        :set (str "#{" (str/join " " (sort kids)) "}")
        :vector (str "[" (str/join " " kids) "]")
        :list (str "(" (str/join " " kids) ")")))
    (show-flag ns node)))

(defn- show-entry
  "A metadata entry as the macros write it: ^:k or ^::k where its value is true, else ^{k v}."
  [ns [_ k v]]
  (if (or (nil? v) (and (api/token-node? v) (true? (api/sexpr v))))
    (str "^" (show-flag ns k))
    (str "^{" (show-flag ns k) " " (show-value ns v) "}")))

(defn- undeclared-concern!
  "Report ::c, the node k, on clause nm, where c resolves to r, a var of another namespace: the
  message gives the concern's right spellings, as the macros do where the lint knows r for a
  concern. With key? true, k is a metadata key; else an element of :concerns. A var of
  clojure.core is no concern, and the message says so, as the macros do."
  [k nm c {rns :ns rname :name :as r} key?]
  (let [full (symbol (str rns) (str rname))
        id (keyword (str rns) (str rname))
        shown (if key? (str "^::" c " on " nm) (str "::" c " in the :concerns of " nm))]
    (finding! k :recognitum/undeclared-concern
              (cond (= 'clojure.core rns)
                    (str shown " names no concern that rec/defconcern defines: a keyword there is a concern's id")
                    (= :concern (concern-status r))
                    (str shown " is not the id of a concern: " c " here is the concern " full ", whose id is " id
                         ". Write " (if key? (str "^" id " or ^{:concerns #{" c "}}") (str c " or " id)))
                    :else
                    (str shown " is not the id of a concern: " c " here is " full ", a var of another namespace,"
                         " and a concern's keyword is its own id. Where " full " is a concern, write " c " or " id)))))

;; The only test that fails when this stops recording a concern's usage is the clj-kondo run over
;; test/corpus, which `clojure -X:test` does not run. After a change here, run
;; `bb test/corpus/corpus_check.bb`: it covers a concern written as a symbol, with an alias and
;; as a keyword.
(defn- element-usage
  "An element of a clause's :concerns, the node k, as clj-kondo reads it: a usage of the
  concern's var, or nil. A symbol, c or alias/c, is a usage itself; ::c and ::alias/c are usages
  of the var at the keyword. Reported: ::c where c is a var that the ns form refers from another
  namespace; a keyword of no namespace; and one that names a var that no rec/defconcern defines,
  where the lint knows the var: a bundle or a bundle's check that this run has read, or a var
  of a namespace in clj-kondo's cache. A plain var of a file that clj-kondo lints for the first
  time is not reported. One that names nothing is clj-kondo's unresolved symbol or var."
  [ns nm k]
  (let [s (sym k)]
    (cond
      (and (api/keyword-node? k) (not (or (:namespaced? k) (namespace (:k k)))))
      (finding! k :recognitum/undeclared-concern
                (str (:k k) " in the :concerns of " nm " names no concern that rec/defconcern defines:"
                     " a keyword there is a concern's id"))

      (or s (api/keyword-node? k))
      (let [kw (:k k)
            c (when-not s (symbol (name kw)))
            node (if s (bare k) (at (symbol (namespace kw) (name kw)) k))
            elsewhere (when-not (or s (namespace kw)) (referred-elsewhere ns c))
            target (cond s (resolved k)
                         (namespace kw) (api/resolve {:name (api/sexpr node)})
                         :else {:ns ns :name c})]
        (cond elsewhere (undeclared-concern! k nm c elsewhere false)
              (= :not-a-concern (some-> target concern-status))
              (finding! k :recognitum/not-a-concern
                        (str (api/sexpr node) " is not a concern: no rec/defconcern defines it")))
        node)

      :else
      (finding! k :recognitum/not-a-concern
                (str k " in the :concerns of " nm " is not a concern: a concern is written as its symbol or its id")))))

(defn- unknown-key!
  "Warn of k, a qualified keyword key on clause nm that is no concern's id, where its namespace
  defines a concern this lint can see: the macros ignore the key, so the check carries no
  concern for it."
  [ns nm k full state]
  (let [n (symbol (namespace full))
        known (file-concerns ns n state)]
    (when (seq known)
      (finding! k :recognitum/unknown-concern-key
                (str "^" (show-flag ns k) " on " nm " names no concern of " n ", whose concerns are "
                     (str/join ", " (sort known)) ": the macros ignore the key, so " nm
                     " carries no concern for it")))))

(defn- clause-concerns!
  "Report what the macros refuse in the metadata of a check's clause and of its name, and warn
  of a key that names no concern of a namespace that defines some. Returns the usages of the
  concerns written there, read outside the scope of the fields and the checks' names, which
  metadata does not see."
  [ns {name-node :name clause :node} state]
  (let [nm (api/sexpr name-node)
        places [[(str "the clause " nm) clause] [(str "the name of " nm) name-node]]
        twice (let [ks (fn [n] (set (for [[kind k] (read-entries ns n)]
                                      (if (= :read kind) (:k k) (full-keyword ns k)))))]
                (set/intersection (ks clause) (ks name-node)))]
    (doseq [[_ k] (read-entries ns clause)
            :when (contains? twice (if (#{:concerns :override} (:k k)) (:k k) (full-keyword ns k)))]
      (finding! k :recognitum/written-twice
                (str (show-flag ns k) " is written on both the clause " nm " and its name: write it in one place")))
    ;; Where one concern key is on both, the finding above names it already.
    (when (empty? (disj twice :override))
      (let [concern-entries (fn [n] (seq (remove (fn [[_ k]] (= :override (:k k))) (read-entries ns n))))
            on-c (concern-entries clause)
            on-n (concern-entries name-node)]
        (when (and on-c on-n)
          (finding! (second (first on-c)) :recognitum/written-twice
                    (str "the concerns of " nm " are written on both the clause, as "
                         (str/join " " (map #(show-entry ns %) on-c)) ", and its name, as "
                         (str/join " " (map #(show-entry ns %) on-n)) ": write them in one place")))))
    (doall
     (for [[place n] places
           [k v] (meta-entries n)
           :let [[kind x] (key-kind ns k)]
           u (case kind
               :read (when (= :concerns x)
                       (cond (api/map-node? v)
                             (let [ks (take-nth 2 (:children v))]
                               (finding! v :recognitum/concerns-form
                                         (str "^{:concerns " v "} on " place ": the value of :concerns is a"
                                              " concern or a collection of concerns other than a map"
                                              (when (and (seq ks) (every? #(or (sym %) (api/keyword-node? %)) ks))
                                                (str ", as in ^{:concerns #{" (str/join " " (sort (map #(show-flag ns %) ks)))
                                                     "}}"))))
                               nil)
                             (contains? #{:set :vector :list} (api/tag v))
                             (keep #(element-usage ns nm %) (:children v))
                             (falsy? v) nil
                             :else (keep #(element-usage ns nm %) [v])))
               :id (when-not (falsy? v) [(at (symbol (namespace x) (name x)) k)])
               :not-id (do (undeclared-concern! k nm (symbol (name (:k k))) x true) nil)
               :other (do (unknown-key! ns nm k x state) nil)
               nil)
           :when u]
       u))))

(defn- override?
  "Whether a clause is an override: :override, true, on it or its name."
  [ns clause]
  (boolean
   (some (fn [n] (some (fn [[kind k v]] (and (= :read kind) (= :override (:k k)) (not (falsy? v))))
                       (read-entries ns n)))
         [(:node clause) (:name clause)])))

(defn- misplaced!
  "Report a check's concerns or :override written on node, a place where the macros do not read
  them. nm names the clause in the remedy; with input? true, the place is an input clause's."
  [ns node place nm input?]
  (when-let [es (seq (read-entries ns node))]
    (let [shown (str/join " " (map #(show-entry ns %) es))]
      (finding! (second (first es)) :recognitum/misplaced-flag
                (str shown " on " place ": "
                     (if input?
                       input-remedy
                       (str "a check's concerns and :override are read on its clause or on its name, as in "
                            shown " (" (or nm "name") " [waits] body)")))))))

(defn- input-clause!
  "Report what the macros refuse of an input clause of bundle: a check's concerns or :override
  on it, its name or its waits."
  [ns {:keys [name waits-node node]} bundle]
  (let [what (str "input clause " (api/sexpr name) " of " (api/sexpr bundle))]
    (misplaced! ns node what nil true)
    (misplaced! ns name (str "the name of " what) nil true)
    (misplaced! ns waits-node (str "the waits of " what) nil true)))

(defn- check-clause!
  "Report what the macros refuse of a check's clause outside its metadata: a check's concerns or
  :override on its waits."
  [ns {:keys [name waits-node]}]
  (misplaced! ns waits-node (str "the waits of " (api/sexpr name)) (api/sexpr name) false))

(defn- sections
  "Split a defining form's tail into [{:bundle node :clauses [...]}... {:own [...]}]."
  [nodes]
  (reduce (fn [acc n]
            (cond
              (rec? n '#{checks}) (conj acc {:checks-token n :own []})
              (api/token-node? n) (conj acc {:bundle n :clauses []})
              (empty? acc) (conj acc {:stray [n]})
              :else (update acc (dec (count acc))
                            (fn [s] (update s (if (:own s) :own :clauses) (fnil conj []) n)))))
          [] nodes))

;; ----------------------------------------------------------------- cycles

(defn- reach
  "The nodes reachable from start by one or more edges."
  [edges start]
  (loop [seen #{} todo (vec (edges start))]
    (if-let [[x & more] (seq todo)]
      (recur (conj seen x) (into (vec more) (when-not (seen x) (edges x))))
      seen)))

(defn- ring
  "A shortest path of edges from start back to start."
  [edges start]
  (loop [paths [[start]] seen #{}]
    (when-let [[path & more] (seq paths)]
      (let [nexts (edges (peek path))]
        (if (some #{start} nexts)
          (conj path start)
          (let [new (remove seen nexts)]
            (recur (into (vec more) (map #(conj path %) new)) (into seen new))))))))

(defn- cycles!
  "Report each cycle of edges once, at the first of clauses ([node name-node]
  pairs, in source order) that lies on it. label gives a node's written name;
  note, given the cycle's nodes, what to add to the message."
  ([clauses edges label] (cycles! clauses edges label (constantly nil)))
  ([clauses edges label note]
   (reduce (fn [done [n at]]
             (let [r (reach edges n)]
               (if (or (done n) (not (contains? r n)))
                 done
                 (do (finding! at :recognitum/wait-cycle
                               (let [path (ring edges n)]
                                 (str "the waits form a cycle: " (str/join " -> " (map label path)) (note path))))
                     (into done (filter #(contains? (reach edges %) n) r))))))
           #{} clauses)))

;; ------------------------------------------------------------------ hooks

(declare defconcern* defcontext* defchecks* defcopy* defproven*)

(defn defconcern [{:keys [node ns lang filename]}]
  (binding [*pin* (pin-of node) *lang* lang *lint-file* filename] (defconcern* node ns)))

(defn- defconcern* [node ns]
  (let [[_ nm doc] (:children node)
        state (in-order! node)
        c (sym nm)]
    (when-let [[t what] (and c (not= :cljs *lang*) (get (:types state) c))]
      (finding! nm :recognitum/name-clash
                (str c " is the name of a " what " of " t ", " (keyword (str ns) (str c)) ": a concern, a check and"
                     " a field of one namespace do not share a name. Rename the concern or the " what)))
    (when c (swap! files update [*lint-file* *lang*] update :concerns conj c))
    (swap! registry assoc [ns c] {:concern true})
    {:node (apply lst (tok 'do)
                  (if (api/string-node? doc) (lst (tok 'def) nm doc (tok nil)) (lst (tok 'def) nm (or doc (tok nil))))
                  (marker-defs [(symbol (str (sym nm) concern-mark))]))}))

(defn defcontext [{:keys [node]}]
  (binding [*pin* (pin-of node)] (defcontext* node)))

(defn- defcontext* [node]
  (let [[_ nm doc sel] (:children node)]
    {:node (if (and (api/string-node? doc) sel)
             (lst (tok 'def) nm doc sel)
             (lst (tok 'def) nm (apply lst (tok 'do) (remove nil? [doc sel]))))}))

(defn defchecks [{:keys [node ns lang filename]}]
  (binding [*pin* (pin-of node) *lang* lang *lint-file* filename] {:node (defchecks* node ns)}))

(defn- defchecks* [node ns]
  (let [[_ nm & more] (:children node)
        [doc [inputs & tail]] (doc-split more)
        state (in-order! node)
        secs (sections tail)
        clauses (map clause-parts (mapcat :own secs))
        named (filter (comp sym :name) clauses)
        checks (set (map (comp sym :name) named))
        ins (set (map sym (:children inputs)))
        shape {:inputs ins
               :checks checks
               :waits (into {} (for [c named] [(sym (:name c)) (set (filter checks (keep sym (:waits c))))]))
               :docs (into {} (for [c named :when (:doc c)] [(sym (:name c)) (api/sexpr (:doc c))]))}]
    (swap! registry assoc [ns (sym nm)] shape)
    (doseq [c (:checks shape)] (swap! registry assoc [ns c] {:check true}))
    (doseq [c clauses] (doseq [b (:body c)] (check-body! b #{} false false)))
    (doseq [c clauses] (check-clause! ns c))
    (doseq [c clauses :when (override? ns c)]
      (finding! (:name c) :recognitum/clause-flag
                (str ":override on " (api/sexpr (:name c)) ": a bundle's check replaces no check; :override is for a"
                     " clause of a type that replaces a check of a bound bundle")))
    (doseq [t (keep :checks-token secs)] (misplaced! ns t (str (api/sexpr t)) nil false))
    (cycles! (for [c named] [(sym (:name c)) (:name c)]) (:waits shape) str)
    (apply lst (tok 'do)
           (def-of nm doc)
           (concat
            (marker-defs (markers (sym nm) shape))
            (for [c clauses] (def-of (bare (:name c)) (:doc c)))
            [(apply lst (tok 'do)
                    (concat (keep :checks-token secs)
                            (mapcat #(clause-concerns! ns % state) clauses)
                            (map #(vct (:waits %)) clauses)))
             (lst (tok 'fn) inputs
                  (vct (concat (map (comp in-body :body) clauses) (map fresh (:children inputs)))))]))))

(defn- copied-def
  "The def of v, a copied check, with doc, its docstring, or none. With none and documented?
  true, it is marked so that clj-kondo does not report a missing docstring. It sits, zero
  width, at v, so that the mark, and a warning, concern this check alone."
  [v doc documented?]
  (binding [*pin* (pin-of v)]
    (cond-> (def-of v (some-> doc string-of))
      (and documented? (not doc)) (vary-meta assoc :clj-kondo/ignore [:missing-docstring]))))

(defn defcopy [{:keys [node ns]}]
  (binding [*pin* (pin-of node)] (defcopy* node ns)))

(defn- defcopy*
  "(rec/defcopy new-name \"doc\"? bundle {check new-check ...}). Each new name is
  written in the source, so it navigates and renames as a var, and the copy needs no
  sight of the bundle to define its vars. A new check has the docstring of the check it copies
  when this run has seen its text; when the cache shows only that the check has one, the new
  check is exempt from clj-kondo's missing-docstring linter, and has none."
  [node ns]
  (let [[_ nm & more] (:children node)
        [doc [bundle names & extra]] (doc-split more)]
    (when (or extra (not (api/map-node? names)))
      (finding! (if (api/map-node? names) (first extra) (or names node)) :recognitum/copy-form
                "rec/defcopy takes a map {check new-check ...} after the bundle, and nothing after it"))
    (if-not (api/map-node? names)
      (do (swap! registry assoc [ns (sym nm)] {:checks-unknown true})
          {:node (apply lst (tok 'do) (def-of nm doc) (when bundle [bundle]))})
      (let [shape (bundle-shape bundle)
            pairs (partition 2 (:children names))
            bns (some-> (sym bundle) namespace)
            renames (into {} (for [[k v] pairs :when (and (sym k) (sym v))] [(sym k) (sym v)]))
            copy {:inputs (:inputs shape)              ; nil: not known
                  :checks (set (map (comp sym second) pairs))
                  :waits (into {} (for [[c ws] (:waits shape) :when (renames c)]
                                    [(renames c) (set (keep renames ws))]))
                  :docs (into {} (for [[c d] (:docs shape) :when (renames c)] [(renames c) d]))
                  :documented (set (keep renames (documented shape)))}
            known? (fn [k] (or (nil? shape) (contains? (:checks shape) (sym k))))]
        (doseq [side [first second]
                :let [nodes (map side pairs)]
                [n seen] (map vector nodes (reductions conj #{} (map sym nodes)))
                :when (seen (sym n))]
          (finding! n :recognitum/copy-duplicate (str (sym n) " is named twice in the rec/defcopy map")))
        (when shape
          (doseq [c (sort (remove (set (map (comp sym first) pairs)) (:checks shape)))]
            (finding! names :recognitum/copy-incomplete
                      (str "no new name for check " c " of bundle " (sym bundle))))
          (doseq [[k _] pairs :when (not (known? k))]
            (finding! k :recognitum/copy-unknown-check
                      (str "bundle " (sym bundle) " has no check " (sym k)))))
        (swap! registry assoc [ns (sym nm)] copy)
        (doseq [c (:checks copy)] (swap! registry assoc [ns c] {:check true}))
        {:node (apply lst (tok 'do)
                      (def-of nm doc)
                      bundle
                      (concat
                       (marker-defs (markers (sym nm) copy))
                       [(vct (for [[k _] pairs :when (known? k)] ; old names: uses of the bundle's checks
                               (at (if bns (symbol bns (str (sym k))) (sym k)) k)))]
                       (for [v (vals (into {} (map (juxt (comp sym second) second)) (reverse pairs)))]
                         (copied-def v (get (:docs copy) (sym v)) ((:documented copy) (sym v))))))}))))

(defn defproven [{:keys [node ns lang filename]}]
  (binding [*pin* (pin-of node) *lang* lang *lint-file* filename] {:node (defproven* node ns)}))

(defn- when-extant-field
  "The field named by ^{:when-extant field} on a bundle binding, checked against
  the type's optional fields. Returns the field's node when it is a field, for
  navigation and rename."
  [{:keys [bundle]} field-syms optional]
  (when-let [[_ v] (first (filter #(= :when-extant (:k (first %))) (meta-entries bundle)))]
    (let [f (sym v)]
      (cond
        (not (contains? field-syms f))
        (finding! v :recognitum/when-extant-field
                  (str (api/sexpr v) " is not a field of this type"))

        (not (contains? optional f))
        (finding! v :recognitum/when-extant-field
                  (str f " is a required field: :when-extant never skips"))

        :else v))))

(defn- gate-of
  "The field a bundle binding's ^{:when-extant field} names, or nil."
  [bundle]
  (some-> (first (filter #(= :when-extant (:k (first %))) (meta-entries bundle))) second sym))

(defn- wait-cycles!
  "Report cycles among the waits the clauses list and the gates the bindings name. A node is an
  own check by its bare name, a check of a bound bundle by its var, or a bound bundle, which
  waits on each of its checks. A bundle check waits on what its defchecks lists among the
  bundle's checks; an override replaces that. Each check of a binding gated on a field,
  overridden or not, reads that field, and so waits on its shape check. Check bodies are not
  read: a cycle through a read written in a body is left to the macros. What a bundle's checks
  wait on is known only for a bundle whose defchecks this run has seen."
  [own-clauses overrides bound field-syms]
  (let [own (set (keep (comp sym :name) own-clauses))
        shape-checks (set (filter field-syms own))
        override-of (into {} (for [c overrides :let [r (resolved (:name c))] :when r] [r c]))
        bindings (for [[{:keys [bundle]} shape] bound
                       :let [r (resolved bundle)] :when (and r shape)]
                   {:var r :bundle bundle :shape shape
                    :gate (let [g (gate-of bundle)] (when (shape-checks g) g))})
        bundle-of (into {} (for [b bindings] [(:var b) b]))
        check-of (into {} (for [b bindings, c (:checks (:shape b))] [{:ns (:ns (:var b)) :name c} b]))
        node (fn [w] (let [s (sym w)]
                       (cond (simple-symbol? s) (when (own s) s)
                             (qualified-symbol? s) (let [r (resolved w)]
                                                     (when (or (override-of r) (bundle-of r) (check-of r)) r)))))
        clause-node (fn [c] (if (:override? c) (resolved (:name c)) (sym (:name c))))
        gate-edges (into {} (for [{:keys [var shape gate]} bindings :when gate, c (:checks shape)]
                              [{:ns (:ns var) :name c} #{gate}]))
        wait-edges (merge
                    (into {} (for [{:keys [var shape]} bindings, c (:checks shape)
                                   :let [n {:ns (:ns var) :name c}] :when (not (override-of n))]
                               [n (for [w (get-in shape [:waits c])] {:ns (:ns var) :name w})]))
                    (into {} (for [c (concat own-clauses overrides) :let [n (clause-node c)] :when n]
                               [n (keep node (:waits c))]))
                    (into {} (for [{:keys [var shape]} bindings]
                               [var (for [c (:checks shape)] {:ns (:ns var) :name c})])))
        label (fn [n] (str (cond (symbol? n) n
                                 (override-of n) (sym (:name (override-of n)))
                                 (bundle-of n) (sym (:bundle (bundle-of n)))
                                 :else (:name n))))]
    (cycles! (keep (fn [c] (when-let [n (clause-node c)] [n (:name c)]))
                   (sort-by #(let [{:keys [row col]} (meta (:name %))] [row col])
                            (concat own-clauses overrides)))
             (merge-with concat wait-edges gate-edges)
             label
             (fn [path]
               (when (some (fn [[a b]] (contains? (get gate-edges a) b)) (partition 2 1 path))
                 " (a check waits on the shape checks of the fields it reads)")))))

(defn- method-clause?
  "Whether node reads as a method implementation, (name [this ...] body...), and not as an
  input clause, whose vector is empty."
  [node]
  (let [[nm params] (:children node)]
    (and (= :list (api/tag node)) (sym nm) (= :vector (api/tag params)) (seq (:children params)))))

(defn- protocol-sections
  "secs with each section that implements a protocol as {:protocol node :methods [...]}: a
  token that names no bundle the hook can see, whose first form is a method, and every
  section after one. A checks section after a protocol, rec/checks or a token that names a
  bundle or whose first form is an input clause, is reported, and kept as it is."
  [secs]
  (first
   (reduce (fn [[out proto] s]
             (let [head (or (:bundle s) (:checks-token s))]
               (cond
                 (and proto (or (:checks-token s) (bundle-shape (:bundle s))
                                (when-let [c (first (:clauses s))] (not (method-clause? c)))))
                 (do (finding! head :recognitum/checks-after-protocol
                               (str (sym head) " follows the protocol " (sym proto)
                                    ": the checks sections, rec/checks and the bundle bindings, come before the protocols"))
                     [(conj out s) proto])

                 (and (:bundle s)
                      (or proto
                          (and (not (bundle-shape (:bundle s))) (method-clause? (first (:clauses s))))))
                 [(conj out {:protocol (:bundle s) :methods (:clauses s)}) (or proto (:bundle s))]

                 :else [(conj out s) proto])))
           [[] nil] secs)))

(defn- wait-use
  "A wait as the code clj-kondo reads, or nil to leave it out: a qualified wait on a name this
  run has not seen, in a namespace with a copy written with no map, may be a check of that
  copy, which is unknown."
  [w]
  (let [{:keys [ns name] :as r} (when (qualified-symbol? (sym w)) (resolved w))]
    (when-not (and r (not (get @registry [ns name]))
                   (some (fn [[[n _] v]] (and (= n ns) (:checks-unknown v))) @registry))
      w)))

(defn- name-clash!
  "Report a field or a check of type T whose id is that of a concern defined before it in this
  file, as the macros refuse it: an own check or a field by its name in ns, a check of a bound
  bundle by its name in the bundle's namespace, where the last definition this run saw under
  that name is a concern. Records the type's fields and checks, so that a later defconcern of
  one of their names is reported."
  [ns T field-nodes own-clauses bound state]
  (let [t (symbol (str ns) (str (sym T)))
        own (concat (for [f field-nodes] [f "field" ns])
                    (for [c own-clauses :when (simple-symbol? (sym (:name c)))] [(:name c) "check" ns])
                    (for [[{:keys [bundle]} shape] bound
                          :let [bns (:ns (resolved bundle))]
                          :when bns
                          c (:checks shape)]
                      [bundle "check" bns c]))]
    (when (not= :cljs *lang*)
      (when-let [[n what bns c] (first (filter (fn [[n _ bns c]]
                                                 (if c
                                                   (:concern (get @registry [bns c]))
                                                   (contains? (:concerns state) (sym n))))
                                               own))]
        (let [c (or c (sym n))]
          (finding! n :recognitum/name-clash
                    (str "the " what " " c " of " (sym T) " has the id of a concern, " (keyword (str bns) (str c))
                         ": a concern, a check and a field of one namespace do not share a name. Rename the "
                         what " or the concern")))))
    (swap! files update [*lint-file* *lang*] update :types into
           (for [[n what _ c] own :when (nil? c) :let [c (sym n)] :when c] [c [t what]]))))

(defn- defproven* [node ns]
  (let [[_ T fields & tail] (:children node)
        field-nodes (:children fields)
        field-syms (set (map sym field-nodes))
        optional (set (for [f field-nodes
                            :when (some #(= :optional (:k %)) (:meta f))]
                        (sym f)))
        required (apply disj field-syms optional)
        all-secs (protocol-sections (sections tail))
        impls (mapcat (fn [s] (cons (:protocol s) (:methods s))) (filter :protocol all-secs))
        secs (remove :protocol all-secs)
        bundles (filter :bundle secs)
        shapes (map (comp bundle-shape :bundle) bundles)
        state (in-order! node)
        clauses (map #(let [c (clause-parts %)] (assoc c :override? (override? ns c))) (mapcat :own secs))
        own-clauses (remove :override? clauses)
        overrides (filter :override? clauses)
        known (when (every? some? shapes)
                (set (for [[{:keys [bundle]} shape] (map vector bundles shapes)
                           :let [bns (:ns (resolved bundle))]
                           c (:checks shape)]
                       {:ns bns :name c})))
        ;; an override must name a check of a bound bundle
        overrides (doall
                   (for [c overrides
                         :let [bad? (and known (not (contains? known (resolved (:name c)))))]]
                     (do (when bad?
                           (finding! (:name c) :recognitum/override-unbound
                                     (str (sym (:name c)) " is not a check of any bundle bound here")))
                         (assoc c :reported bad?))))
        when-extants (doall (keep #(when-extant-field % field-syms optional) bundles))]
    ;; input clauses against the bundle's inputs
    (doseq [[{:keys [bundle clauses]} shape] (map vector bundles shapes)
            :when (:inputs shape)
            :let [named (set (map (comp sym :name clause-parts) clauses))]]
      (doseq [c clauses :let [n (:name (clause-parts c))]
              :when (not (contains? (:inputs shape) (sym n)))]
        (finding! n :recognitum/unknown-input
                  (str "bundle " (sym bundle) " has no input " (sym n))))
      (doseq [i (sort (remove named (:inputs shape)))]
        (finding! bundle :recognitum/missing-input
                  (str "no clause binds input " i " of bundle " (sym bundle)))))
    ;; a bundle bound twice
    (reduce (fn [seen b]
              (let [r (resolved b)]
                (when (contains? seen r)
                  (finding! b :recognitum/bound-twice
                            (str "bundle " (sym b) " is bound twice in this type")))
                (cond-> seen r (conj r))))
            #{} (map :bundle bundles))
    (wait-cycles! own-clauses overrides (map vector bundles shapes) field-syms)
    ;; a bare wait names an own check; one that names a field with no shape check, or a var (a
    ;; bundle check, a function of clojure.core), is reported here; one that names nothing is
    ;; clj-kondo's unresolved symbol
    (let [own (set (map (comp sym :name) own-clauses))]
      (doseq [c clauses, w (:waits c)
              :let [s (sym w)]
              :when (and (simple-symbol? s) (not (own s))
                         (or (field-syms s) (resolved w)))]
        (finding! w :recognitum/unknown-wait
                  (str s " is not a check of this type"
                       (let [{:keys [ns name] :as r} (resolved w)
                             e (when r (get @registry [ns name]))
                             what (cond (:check e) "bundle's check"
                                        (or (:checks e) (:checks-unknown e)) "bundle")]
                         (when what
                           (str ". A wait on a " what " is qualified: " (symbol (str ns) (str name)))))))))
    (doseq [c clauses] (doseq [b (:body c)] (check-body! b required false false)))
    (doseq [c clauses] (check-clause! ns c))
    (doseq [{:keys [bundle clauses]} bundles]
      (misplaced! ns bundle (str "the binding of " (api/sexpr bundle)) nil false)
      (doseq [c clauses] (input-clause! ns (clause-parts c) bundle)))
    (doseq [t (keep :checks-token secs)]
      (misplaced! ns t (str (api/sexpr t)) nil false))
    (name-clash! ns T field-nodes own-clauses (map vector bundles shapes) state)
    (let [shape-check? #(contains? field-syms (sym (:name %)))
          invariants (remove shape-check? own-clauses)]
      ;; Fields are the outer scope. A shape check's name is a use of its field,
      ;; so the field and its shape check rename together. Invariants are letfn
      ;; locals, seen by the waits but not by the bodies.
      (lst (tok 'do)
           (apply lst (tok 'defrecord) T (vct (map fresh field-nodes)) impls)
           (vct (mapcat #(clause-concerns! ns % state) clauses))
           (lst (tok 'fn) fields
                (vct (concat
                      [(apply lst (tok 'letfn)
                              (vct (for [c invariants] (lst (bare (:name c)) (vct []) (tok nil))))
                              (concat (keep :checks-token secs)
                                      (map (comp bare :bundle) bundles)
                                      (map (comp bare :name) (remove :reported overrides))
                                      (map #(vct (keep wait-use (:waits %))) clauses)
                                      [(vct (map (comp fresh :name) invariants))]))]
                      when-extants
                      (map (comp bare :name) (filter shape-check? own-clauses))
                      (mapcat (comp (partial mapcat (comp :body clause-parts)) :clauses) bundles)
                      (map (comp in-body :body) clauses)
                      (map fresh field-nodes))))))))
