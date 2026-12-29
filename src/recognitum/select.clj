(ns recognitum.select
  "Selections, and [[select]], which finds the checks that a selection selects in one type.

  A selection is one of:

  - a keyword: a check id or a concern id;
  - a concern, a bundle, or a bundle's check;
  - [[every]], [[shape]] or [[pure]], or what [[fetching]], [[reading]], [[except]] or
    [[union]] returns.

  A keyword names a concern or a bundle's check through a var: the var that `defconcern` or
  `defchecks` made, interned under the keyword's name in the keyword's namespace. Any other
  keyword is a type's own check id, and [[select]] refuses one that the type lacks.

  A type, here, is the map by which the record layer describes a definition. This namespace
  reads its `:name`, its `:optional`, its `:by-id`, and its `:checks`, each
  `{:id :concerns :waits :reads :sources :fetches? :shape-of}`."
  (:require
   [clojure.set :as set]))

(defrecord Concern [id doc])

(defn concern
  "The concern whose id is `id`, a qualified keyword, with the docstring `doc`."
  [id doc]
  (->Concern id doc))

(defn named
  "The concern or bundle check that keyword `k` names: the value of the var interned under
  `k`'s name in `k`'s namespace, where that is a concern or a bundle's check whose id is `k`.
  Nil otherwise."
  [k]
  (when-let [n (some-> (namespace k) symbol find-ns)]
    (when-let [v (.findInternedVar ^clojure.lang.Namespace n (symbol (name k)))]
      (when (.isBound ^clojure.lang.Var v)
        (let [x @v]
          (when (and (or (instance? Concern x) (and (map? x) (= :check (:recognitum/kind x))))
                     (= k (:id x)))
            x))))))

(def every "Selects every check." {::op :every})
(def shape "Selects every shape check: each check named after its field." {::op :shape})
(def pure "Selects every check that reads no source." {::op :pure})

(defn fetching
  "Selects the checks that read `source`: a var, or what a var holds when the selection is used,
  through any vars between them. Where a check's body names its source by a plain symbol, what the
  var held when the check was defined selects it too."
  [source]
  {::op :fetching :source source})

(defn by-source?
  "Whether `sel` is or holds a [[fetching]], so that what it selects in a type can change when a
  var does."
  [sel]
  (or (= :fetching (::op sel)) (true? (::by-source? sel))))

(defn- combining
  "`sel`, which combines the selections `parts`, marked where [[by-source?]] is true of one."
  [sel parts]
  (cond-> sel (some by-source? parts) (assoc ::by-source? true)))

(defn reading
  "Selects the checks that read the field whose key is `k`, directly or through a bundle's input."
  [k]
  {::op :reading :key k})

(defn except
  "Selects the checks that `s` selects, less those that any of `xs` selects."
  [s & xs]
  (combining {::op :except :s s :xs (vec xs)} (cons s xs)))

(defn union
  "Selects the checks that any of `xs` selects."
  [& xs]
  (combining {::op :union :xs (vec xs)} xs))

(defn keywords
  "Every keyword in selection `sel`, inside `except` and `union` too."
  [sel]
  (cond (keyword? sel) [sel]
        (#{:except :union} (when (map? sel) (::op sel)))
        (mapcat keywords (cond->> (:xs sel) (= :except (::op sel)) (cons (:s sel))))
        :else []))

(defn- held
  "What each var that a check of `type` names as a source holds now, by var, and what each var held
  by one of those holds."
  [type]
  (loop [held {}, vars (filter var? (mapcat :sources (:checks type)))]
    (if-let [[v & more] (seq vars)]
      (if (contains? held v)
        (recur held more)
        (let [x @v]
          (recur (assoc held v x) (cond->> more (var? x) (cons x)))))
      held)))

(defn- leads-to?
  "Whether the var `v` is `source`, or holds it by `held`, through any vars between them."
  [held v source]
  (loop [x v, seen #{}]
    (or (= source x)
        (and (var? x)
             (not (contains? seen x))
             (recur (held x) (conj seen x))))))

(defn- fetching-ids
  "The ids of the checks of `type` that read `source`: those with a constant or a captured value
  equal to it, or with a var that [[leads-to?]] it by `held`, as [[held]] returns it."
  [type held source]
  (let [reads? (fn [s]
                 (cond (var? s) (leads-to? held s source)
                       ;; a captured value is only compared: a var in it may be one that the check no
                       ;; longer reads
                       (map? s) (= source (::captured s))
                       :else    (= source s)))]
    (set (for [c (:checks type) :when (some reads? (:sources c))] (:id c)))))

(defn settled
  "`sel` with each [[fetching]] in it held to the checks that it selects in `type` now, so that
  what it selects there no longer changes when a var does. Each var is read once. `sel` itself
  where it holds no [[fetching]]. A call that reads its selection more than once settles it
  first."
  [type sel]
  (if-not (by-source? sel)
    sel
    (let [held (held type)
          settle (fn settle [sel]
                   (if-not (by-source? sel)
                     sel
                     (case (::op sel)
                       :fetching (if (::ids sel) sel (assoc sel ::ids (fetching-ids type held (:source sel))))
                       :except   (assoc sel :s (settle (:s sel)) :xs (mapv settle (:xs sel)))
                       :union    (assoc sel :xs (mapv settle (:xs sel))))))]
      (settle sel))))

(defn select
  "The ids of the checks of `type` that `sel` selects, without the checks that they wait on
  ([[closure]] adds those). A selection may select nothing in `type`. Throws ex-info whose
  `:error` is:

  - `:recognitum/unknown-name` for a keyword that names no check of `type`, no concern and no
    bundle check;
  - `:recognitum/not-a-selection` where `sel` is not a selection."
  [type sel]
  (let [checks (:checks type)
        ids (set (map :id checks))
        carrying (fn [t] (set (for [c checks :when (contains? (:concerns c) t)] (:id c))))]
    (cond
      (keyword? sel) (if (contains? ids sel)
                       #{sel}
                       (let [x (named sel)]
                         (cond (instance? Concern x) (carrying sel)
                               x #{}
                               :else (throw (ex-info (str (:name type) " has no check " sel
                                                          ", and no concern or bundle check is named " sel)
                                                     {:error :recognitum/unknown-name :name sel
                                                      :type (:name type)})))))
      (instance? Concern sel) (carrying (:id sel))
      (= :check (:recognitum/kind sel)) (if (contains? ids (:id sel)) #{(:id sel)} #{})
      (= :bundle (:recognitum/kind sel)) (set/intersection ids (set (map :id (vals (:checks sel)))))
      :else
      (case (::op sel)
        :every    ids
        :shape    (set (keep #(when (:shape-of %) (:id %)) checks))
        :pure     (set (for [c checks :when (not (:fetches? c))] (:id c)))
        :fetching (or (::ids sel) (fetching-ids type (held type) (:source sel)))
        :reading  (set (for [c checks :when (contains? (:reads c) (:key sel))] (:id c)))
        :except   (set/difference (select type (:s sel)) (set (mapcat #(select type %) (:xs sel))))
        :union    (set (mapcat #(select type %) (:xs sel)))
        (throw (ex-info (str "not a selection: " (pr-str sel)) {:error :recognitum/not-a-selection
                                                                :selection sel}))))))

(defn excepted
  "Every id of `type` that an `except` inside `sel` removed."
  [type sel]
  (case (when (map? sel) (::op sel))
    :except (into (set (mapcat #(select type %) (:xs sel))) (excepted type (:s sel)))
    :union  (set (mapcat #(excepted type %) (:xs sel)))
    #{}))

(defn closure
  "`ids` and every check of `type` they wait on, directly or through others."
  [type ids]
  (loop [acc (set ids)]
    (let [more (into acc (mapcat #(get-in type [:by-id % :waits])) acc)]
      (if (= more acc) acc (recur more)))))

(defn floor
  "The shape checks of `type` that every proof of `data` needs: those of the type's required
  fields, and those of the optional fields that `data` holds."
  [type data]
  (set (for [c (:checks type) :let [k (:shape-of c)]
             :when (and k (or (not (contains? (:optional type) k)) (contains? data k)))]
         (:id c))))
