(ns recognitum.record.selection
  "What a selection asks of a type: the checks it selects, the presence checks of the required
  fields among them, the required fields whose presence it asks, whether it selects nothing,
  and the refusal of a seal by a selection that selects nothing."
  (:require
   [clojure.set :as set]
   [clojure.string :as str]
   [recognitum.select :as select]))

(defn- presence
  "The id that stands for the presence check of the required field `f`, a check with no name
  of its own."
  [f]
  [:recognitum.record/present f])

(defn- selected
  "The checks of `type` that `sel` selects, the presence checks of its required fields among
  them. A presence check has no name, is a shape check of its field, reads no source and reads
  its field alone, so a selection selects it as it would any check of that kind."
  [type sel]
  (let [required (:required type)
        op (when (map? sel) (::select/op sel))]
    (case op
      (:every :shape :pure) (into (select/select type sel) (map presence) required)
      :reading (cond-> (select/select type sel) (contains? required (:key sel)) (conj (presence (:key sel))))
      :union (into #{} (mapcat #(selected type %)) (:xs sel))
      :except (reduce set/difference (selected type (:s sel)) (map #(selected type %) (:xs sel)))
      (select/select type sel))))

(defn- asked*
  "The required fields of `type` whose presence `sel` asks: those whose presence check `sel`
  selects, and those that a check `sel` selects, or a check that one waits on, reads. Every
  check waits on the presence check of each required field it reads."
  [type sel]
  (let [required (:required type)
        s (selected type sel)]
    (into (into #{} (keep #(when (vector? %) (second %))) s)
          (comp (mapcat #(get-in type [:by-id % :reads])) (filter required))
          (select/closure type (remove vector? s)))))

(defn- asked-v
  "[[asked*]] as a vector."
  [type sel]
  (vec (sort-by str (asked* type sel))))

(defn- nothing*?
  "Whether `sel` selects no check of `type`, presence checks among them."
  [type sel]
  (empty? (selected type sel)))

(defn- kept
  "`(work-out type sel)`, kept in `cache`, one of the type's caches by selection, while it has
  room. What a selection by source selects can change, so it is worked out at each call."
  [^java.util.concurrent.ConcurrentHashMap cache work-out type sel]
  (let [found (when (some? sel) (.get cache sel))]
    (if (some? found)
      found
      (let [x (work-out type sel)]
        (when (and (< (.size cache) 1000) (not (select/by-source? sel)))
          (.putIfAbsent cache sel x))
        x))))

(defn asked
  "[[asked*]] as a vector, [[kept]] per type and selection."
  [type sel]
  (if (= select/every sel)
    (:recognitum.record/required-v type)
    (kept (:recognitum.record/asked type) asked-v type sel)))

(defn nothing?
  "Whether `sel` selects no check of `type` and asks the presence of none of its required
  fields, [[kept]] per type and selection."
  [type sel]
  (kept (:recognitum.record/nothing type) nothing*? type sel))

(defn refused-for?
  "Whether a seal by `sel` of a value of the unsealed `type` is refused for its selection: `sel`
  is not every and selects nothing in `type`."
  [type sel]
  (and (not= select/every sel) (nothing? type sel)))

(defn- show-source
  "Source `src` as a caller writes it: the qualified name of the var that holds it where `src`
  is the function of a top-level `defn` and that var still holds it, else as it prints."
  [src]
  (or (when (fn? src)
        (let [cn (.getName (class src))
              i (.indexOf cn "$")]
          ;; a top-level defn compiles to the class ns$name; a nested fn's class has more parts
          (when (and (pos? i) (neg? (.indexOf cn "$" (inc i))))
            (let [s (symbol (clojure.lang.Compiler/demunge cn))
                  v (some-> (find-ns (symbol (namespace s))) (.findInternedVar (symbol (name s))))]
              (when (and v (.isBound ^clojure.lang.Var v) (identical? src @v))
                (str s))))))
      (pr-str src)))

(defn- show-selection
  "`sel` as a caller writes it."
  [sel]
  (cond (keyword? sel) (str sel)
        (instance? recognitum.select.Concern sel) (str (:id sel))
        (= :check (:recognitum/kind sel)) (str (:id sel))
        (= :bundle (:recognitum/kind sel)) (str (:name sel))
        :else (case (::select/op sel)
                :every "rec/every"
                :shape "rec/shape"
                :pure "rec/pure"
                :fetching (str "(rec/fetching " (show-source (:source sel)) ")")
                :reading (str "(rec/reading " (:key sel) ")")
                :except (str "(rec/except " (str/join " " (map show-selection (cons (:s sel) (:xs sel)))) ")")
                :union (str "(rec/union" (apply str (map #(str " " (show-selection %)) (:xs sel))) ")")
                (pr-str sel))))

(defn- would-select
  "A check that `sel`, a selection other than a concern, would select, in words."
  [sel]
  (case (when (map? sel) (::select/op sel))
    :fetching (str "a check whose body reads " (show-source (:source sel)))
    :reading (str "a check that reads the field " (:key sel))
    "a check that it selects"))

(defn selects-nothing-refusal
  "The refusal of a seal by `sel` of a value of the unsealed `type`, in which `sel` selects
  nothing."
  [type sel]
  (let [tname (:name type)
        t (name tname)
        concern (cond (instance? recognitum.select.Concern sel) (:id sel)
                      (keyword? sel) (when (instance? recognitum.select.Concern (select/named sel)) sel))]
    (ex-info (if concern
               (str tname " has no check that carries " concern ", so a seal by it would prove nothing."
                    " If a check of " t " should carry it, write it in that check's metadata, as in"
                    " ^{:concerns #{" concern "}} (check [waits] body). If " t " has nothing to prove for"
                    " it, give " t " a check that carries it and passes, as in ^{:concerns #{" concern
                    "}} (nothing-to-prove [] \"Why " t " has nothing to prove.\" true)")
               (str tname " has no check that " (show-selection sel) " selects, and no required field"
                    " whose presence it asks, so a seal by it would prove nothing. If " t " should prove"
                    " it, give " t " " (would-select sel)))
             {:error :recognitum/selects-nothing :type tname :selection sel})))

(defn absent-of
  "The fields of `ask`, a vector, that `data` does not hold, or nil where it holds each."
  [ask data]
  (let [^clojure.lang.IPersistentVector ask ask
        n (.count ask)]
    (loop [i 0]
      (cond (== i n) nil
            (contains? data (.nth ask i)) (recur (inc i))
            :else (into #{} (remove #(contains? data %)) ask)))))
