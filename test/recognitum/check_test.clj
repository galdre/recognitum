(ns recognitum.check-test
  "Selections, check-all across types, and what proves? asks."
  (:require
   [clojure.test :refer [deftest is testing]]
   [recognitum.core :as rec]
   [recognitum.engine.runner :as runner]
   [recognitum.engine.waves :as waves]
   [recognitum.example.ballot :as ballot]
   [recognitum.example.db :as db]
   [recognitum.example.perms :as perms]
   [demo.heist :as h])
  (:import
   (recognitum.example.ballot Ballot Tally)
   (demo.heist Heist)))

(def row {::ballot/id 1 ::ballot/choice "Yes" ::ballot/ballot-box-id 1 ::ballot/spoiled false
          ::ballot/cast-by "ann"})

(def tally {::ballot/id 7 ::ballot/label "Turnout" ::ballot/ballot-box-id 2 ::ballot/counted-by "cy"})

;;; ------------------------------------------------------------------ selections

(deftest selections-name-checks-in-a-type
  (is (= #{::ballot/choice ::ballot/ballot-box-id ::ballot/spoiled} (rec/checks-of rec/shape Ballot)))
  (is (= #{::perms/may-cast ::perms/stored-may-cast ::ballot/moves-only-where-allowed}
         (rec/checks-of perms/permission Ballot)
         (rec/checks-of ::perms/permission Ballot))
      "a concern by its var or its keyword")
  (is (= #{::ballot/officer-active} (rec/checks-of (rec/fetching db/officers) Ballot)))
  (is (= #{::ballot/choice ::ballot/ballot-box-id ::ballot/spoiled ::ballot/not-spoiled-on-edit
           ::ballot/moves-only-where-allowed}
         (rec/checks-of rec/pure Ballot)))
  (is (= #{::perms/stored-box-exists ::perms/stored-may-cast ::ballot/not-spoiled-on-edit}
         (rec/checks-of (rec/union (rec/reading ::ballot/stored-ballot-box-id)
                                   (rec/reading ::ballot/stored-spoiled))
                        Ballot)))
  (is (= #{::ballot/choice} (rec/checks-of (rec/except rec/shape ::ballot/ballot-box-id ::ballot/spoiled) Ballot)))
  (testing "a selection that names nothing in a type selects nothing there"
    (is (= #{} (rec/checks-of perms/permission Heist)))
    (is (rec/proves? h/italian-job perms/permission))))

(defn- refusal [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e [(ex-message e) (ex-data e)])))

(deftest a-keyword-naming-nothing-is-refused-when-the-selection-is-built
  (is (= ["no concern, bundle check or check of a type is named :recognitum.example.perms/permision"
          {:error :recognitum/unknown-name :name ::perms/permision}]
         (refusal #(rec/except rec/every ::perms/permision))))
  (is (= :recognitum/unknown-name (:error (second (refusal #(rec/union rec/shape ::ballot/chioce))))))
  (is (= :recognitum/unknown-name (:error (second (refusal #(rec/union :no.such.ns/check))))))
  (testing "a concern, a bundle check, or a check of a type of the keyword's namespace is accepted"
    (is (map? (rec/union ::perms/permission ::perms/may-cast ::ballot/choice ::ballot/officer-active)))))

(deftest a-keyword-naming-nothing-in-the-base-of-except-is-refused-when-the-selection-is-built
  (is (= :recognitum/unknown-name (:error (second (refusal #(rec/except ::perms/permision ::perms/permission))))))
  (is (= :recognitum/unknown-name
         (:error (second (refusal #(rec/union rec/shape (rec/except ::ballot/chioce ::ballot/choice))))))))

(def same-permission "A second var holding the concern `perms/permission`." perms/permission)

(def lookalike "A map with an `:id` that is no concern and no check." {:id ::lookalike :kind :check})

(deftest a-keyword-names-a-concern-or-bundle-check-only-by-the-var-of-its-own-id
  (testing "a var of another name that holds a concern names nothing"
    (is (= :recognitum/unknown-name (:error (second (refusal #(rec/union ::same-permission))))))
    (is (= :recognitum/unknown-name (:error (second (refusal #(rec/proves? h/italian-job ::same-permission)))))))
  (testing "a var holding a map whose :id is the keyword, but which is no check, names nothing"
    (is (= :recognitum/unknown-name (:error (second (refusal #(rec/union ::lookalike))))))
    (is (= :recognitum/unknown-name (:error (second (refusal #(rec/checks-of ::lookalike Ballot))))))
    (is (= :recognitum/unknown-name (:error (second (refusal #(rec/check (rec/draft Ballot) ::lookalike))))))))

(deftest an-own-check-id-a-type-lacks-is-refused-when-the-selection-meets-the-type
  (is (= ["recognitum.example.ballot/Ballot has no check :recognitum.example.ballot/chioce, and no concern or bundle check is named :recognitum.example.ballot/chioce"
          {:error :recognitum/unknown-name :name ::ballot/chioce :type 'recognitum.example.ballot/Ballot}]
         (refusal #(rec/checks-of ::ballot/chioce Ballot))))
  (is (= 'demo.heist/Heist (:type (second (refusal #(rec/checks-of ::ballot/choice Heist)))))
      "another type's own check")
  (is (= 'recognitum.example.ballot/Tally
         (:type (second (refusal #(rec/checks-of (rec/union ::ballot/officer-active) Tally))))))
  (is (= :recognitum/unknown-name (:error (second (refusal #(rec/check (rec/draft Ballot) ::perms/permision)))))))

(deftest a-concern-or-bundle-check-a-type-lacks-selects-nothing-in-it
  (is (= #{} (rec/checks-of ::perms/permission Heist)))
  (is (= #{} (rec/checks-of ::perms/may-cast Heist)))
  (is (= #{} (rec/checks-of perms/may-cast Heist))))

;;; ------------------------------------------------------------------ check-all

(deftest check-all-runs-a-group-of-several-types-in-one-run
  (let [runs (atom [])
        run-all waves/run-all
        drafts [(into (rec/draft Ballot) row)
                (into (rec/draft Tally) tally)
                (into (rec/draft Ballot) (assoc row ::ballot/cast-by "bob"))]]
    (with-redefs [waves/run-all (fn [items] (swap! runs conj (count items)) (run-all items))]
      (let [[a b c] (rec/check-all drafts perms/may-cast)]
        (is (true? a))
        (is (true? b))
        (is (= #{::perms/may-cast} (set (keys (:failed c)))))))
    (is (= [3] @runs))))

(def ^:private runs (atom []))

(rec/defproven Counted [a b]
  rec/checks
  (a [] (swap! runs conj ::a) (int? a))
  (b [] (swap! runs conj ::b) (int? b))
  (a-below-b [] (swap! runs conj ::a-below-b) (< a b)))

(deftest check-all-remembers-on-each-draft-as-check-does
  (let [d1 (into (rec/draft Counted) {::a 1 ::b 2})
        d2 (into (rec/draft Counted) {::a 3 ::b 4})
        v (map->Counted {::a 5 ::b 6})]
    (reset! runs [])
    (is (= [true true true] (rec/check-all [d1 d2 v] rec/shape)))
    (is (= {::a 2 ::b 2} (frequencies @runs)) "the sealed value runs nothing")
    (is (= #{::a ::b} (rec/proven-checks d1) (rec/proven-checks d2)))
    (is (rec/sealed? v))
    (is (= (rec/checks-of rec/every Counted) (rec/proven-checks v)))
    (testing "sealing each draft runs only the rest"
      (reset! runs [])
      (is (instance? Counted (rec/seal d1)))
      (is (instance? Counted (rec/seal d2)))
      (is (= [::a-below-b ::a-below-b] @runs))))
  (testing "a failed check is not remembered, and a check that did not run is left as it was"
    (let [d (into (rec/draft Counted) {::a 1 ::b "two"})]
      (rec/check d ::a)
      (is (= [{:failed {::b {:data false :blocked #{::a-below-b}}} :blocked #{::a-below-b}}]
             (rec/check-all [d] rec/every)))
      (is (= #{::a} (rec/proven-checks d))))))

(deftest check-all-refuses-a-displaced-value-and-runs-nothing
  ;; A value of an earlier definition proves nothing, and check-all refuses it, as a write does,
  ;; running no check of that definition or of the current one.
  (let [ns' (create-ns 'recognitum.check-test.displaced)
        ran (atom 0)
        _ (intern ns' 'ran ran)
        define #(binding [*ns* ns']
                  (refer-clojure)
                  (eval '(recognitum.core/defproven R [a] recognitum.core/checks (a [] (swap! ran inc) (int? a)))))
        _ (define)
        old ((ns-resolve ns' 'map->R) {:recognitum.check-test.displaced/a 1})]
    (define)
    (reset! ran 0)
    (is (= :recognitum/displaced
           (:error (try (rec/check-all [old] rec/every) nil
                        (catch clojure.lang.ExceptionInfo e (ex-data e))))))
    (is (zero? @ran))))

(deftest check-all-runs-nothing-on-sealed-values
  (let [runs (atom 0)
        run-all waves/run-all
        values [(ballot/map->Ballot row) h/italian-job]]
    (with-redefs [waves/run-all (fn [items] (swap! runs inc) (run-all items))]
      (is (= [true true] (rec/check-all values rec/every))))
    (is (zero? @runs))))

(deftest a-wait-pulls-back-a-check-that-except-removed
  (let [d (into (rec/draft Ballot) (dissoc row ::ballot/cast-by))
        sel (rec/except rec/every perms/permission)]
    (testing "officer-active waits on box-exists only, so leaving out permissions leaves out may-cast"
      (is (true? (rec/check d sel))))
    (testing "a check that waits on may-cast pulls it back, and the report says why it ran"
      (let [T (binding [*ns* (the-ns 'recognitum.example.ballot)]
                (eval '(rec/defproven Puller [ballot-box-id ^:optional cast-by]
                         perms/cast-into-box
                         (voter [] cast-by)
                         (ballot-box-id [] ballot-box-id)
                         rec/checks
                         (audited [perms/cast-into-box] true))))
            r (rec/check (into (rec/draft T) {::ballot/ballot-box-id 1}) sel)]
        (is (= #{::perms/may-cast} (set (keys (:failed r)))))
        (is (= #{::ballot/audited} (get-in r [:pulled-back ::perms/may-cast :waited-on-by])))
        (is (re-find #"ran although an except removed it" (get-in r [:pulled-back ::perms/may-cast :hint])))
        (testing "and check-all reports it alike, for each draft of a group"
          (let [d (into (rec/draft T) {::ballot/ballot-box-id 1})]
            (is (= [r r] (rec/check-all [d (into (rec/draft T) {::ballot/ballot-box-id 1})] sel)))))))))

(rec/defproven Chain [x]
  rec/checks
  (x [] (int? x))
  (positive [x] (pos? x))
  (small [positive] (< x 10))
  (tiny [small] (< x 5)))

(deftest the-hint-of-a-pulled-back-check-says-whether-it-ran
  (let [sel (rec/except rec/every ::small)
        hint #(get-in (rec/check (assoc (rec/draft Chain) ::x %) sel) [:pulled-back ::small])]
    (testing "a removed check that failed ran"
      (is (= {:waited-on-by #{::tiny}
              :hint (str ::small " ran although an except removed it, because " ::tiny " waits on it,"
                         " and a check runs whenever a check that waits on it runs. To leave it out, also"
                         " remove " ::tiny ".")}
             (hint 20))))
    (testing "a removed check that a failure blocked did not run"
      (is (= {:waited-on-by #{::tiny}
              :hint (str ::small " was part of the run although an except removed it, because " ::tiny
                         " waits on it. It did not run, because a check that it waits on, directly or through"
                         " other checks, failed. To leave it out, also remove " ::tiny ".")}
             (hint -1))))))

;;; ------------------------------------------------------------------ proves?

(deftest proves?-holds-for-every-sealed-value-and-asks-a-drafts-memory
  (is (rec/proves? (ballot/map->Ballot row) rec/every))
  (let [d (into (rec/draft Ballot) row)]
    (is (not (rec/proves? d rec/shape)))
    (rec/check d rec/shape)
    (is (rec/proves? d rec/shape))
    (testing "a check runs with what it waits on"
      (rec/check d ::ballot/moves-only-where-allowed)
      (is (every? (rec/proven-checks d) [::perms/may-cast ::perms/box-exists])))
    (testing "every shape check of a present or required field is a floor under each proof"
      (let [d (into (rec/draft Ballot) row)]
        (rec/check d ::perms/box-exists)
        (is (not (rec/proves? d ::perms/box-exists)))
        (rec/check d rec/shape)
        (is (rec/proves? d ::perms/box-exists))))
    (is (contains? (rec/proven-concerns (rec/draft (ballot/map->Ballot row))) ::perms/permission)))
  (is (not (rec/proves? row rec/every)) "a plain map proves nothing"))

(deftest the-floor-under-a-drafts-proof-is-its-shape-checks-only
  (let [d (into (rec/draft Counted) {::a 1 ::b 2})]
    (rec/check d ::a)
    (is (not (rec/proves? d ::a)) "the shape check of the required field b is part of every proof")
    (rec/check d ::b)
    (is (rec/proves? d ::a))
    (is (not (contains? (rec/proven-checks d) ::a-below-b)) "an invariant that was not asked for is not")))

;;; ------------------------------------------------------------- runs on the calling thread

(def ^:private lookups (atom 0))

(defn- listed
  "A source that lists every key it is asked for. Counts its calls."
  [ks]
  (swap! lookups inc)
  (into {} (map (fn [k] [k true])) ks))

(rec/defproven Sourced [a b crew]
  rec/checks
  (a [] (int? a))
  (b [] (int? b))
  (crew [] (set? crew))
  (all-listed [] (every? true? (vals (rec/fetch-each listed crew)))))

(rec/defproven Unsourced [a b]
  rec/checks
  (a [] (int? a))
  (b [] (int? b))
  (a-below-b [] (< a b)))

(defn- engine-runs
  "How many times `f` calls the engine's full run, and what it returns."
  [f]
  (let [n (atom 0)
        run-all waves/run-all]
    (with-redefs [waves/run-all (fn [items] (swap! n inc) (run-all items))]
      (let [r (f)] [@n r]))))

(deftest a-run-with-every-source-check-assumed-skips-the-engines-full-run
  ;; Every source check left out of a run, the checks left run on the calling thread, which
  ;; costs a fraction of the full run.
  (let [v (map->Sourced {::a 1 ::b 2 ::crew #{:x}})]
    (testing "a type with no source check"
      (is (= [0 true] (update (engine-runs #(map->Unsourced {::a 1 ::b 2})) 1 rec/sealed?)))
      (is (= [0 true] (update (engine-runs #(merge (map->Unsourced {::a 1 ::b 2}) {::a 0 ::b 3})) 1 rec/sealed?)))
      (is (= [0 true] (update (engine-runs #(rec/seal (into (rec/draft Unsourced) {::a 1 ::b 2}))) 1 rec/sealed?))))
    (testing "a type with one, where the run leaves it out"
      (is (= [0 true] (update (engine-runs #(merge v {::a 5 ::b 6})) 1 rec/sealed?)))
      (is (= [0 true] (update (engine-runs #(rec/seal (assoc (rec/draft v) ::a 7))) 1 rec/sealed?)))
      (is (= [0 true] (engine-runs #(rec/check (assoc (rec/draft v) ::b 3) ::b)))))
    (testing "a run that includes it goes through the full run, which calls the source"
      (reset! lookups 0)
      (is (= [1 true] (update (engine-runs #(merge v {::a 5 ::crew #{:y}})) 1 rec/sealed?)))
      (is (= 1 @lookups)))))

(defn- twelve-in
  "Defines `Twelve`, twelve fields each with a check that reads that field alone, in a namespace
  made for the call, so that no earlier run has filled the type's cache of runners. Returns
  the namespace."
  []
  (let [n (create-ns (gensym "recognitum.check-test.twelve"))
        fields (mapv #(symbol (str "f" %)) (range 12))]
    (binding [*ns* n]
      (refer-clojure)
      (eval `(rec/defproven ~'Twelve ~fields
               rec/checks
               ~@(for [f fields] (list f [] (list 'int? f))))))
    n))

(deftest a-seal-builds-no-runner-for-a-draft-that-passes-everything-or-past-a-thousand-masks
  ;; each check reads its own field alone, so each set of fields a draft changes is its own mask
  (let [n (twelve-in)
        ks (mapv #(keyword (str (ns-name n)) (str "f" %)) (range 12))
        v (@(ns-resolve n 'map->Twelve) (zipmap ks (range)))
        writing (fn [bits x] (reduce (fn [d i] (if (bit-test bits i) (assoc d (ks i) x) d)) (rec/draft v) (range 12)))
        error (fn [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))
        builds (atom 0)
        runner runner/runner]
    (try
      (with-redefs [runner/runner (fn [& args] (swap! builds inc) (apply runner args))]
        (is (= v (rec/seal (rec/draft v))))
        (is (= 0 @builds) "a draft that passes every check runs none")
        (doseq [bits (range 1 1100)]
          (rec/seal (writing bits 100)))
        (is (= 1000 @builds) "one runner for each of the first thousand masks, none after")
        (is (= :recognitum/check-failed (error #(rec/seal (writing 2r101 "x"))))
            "a mask kept still runs its checks")
        (is (= :recognitum/check-failed (error #(rec/seal (writing 2r110000000000 "x"))))
            "a mask past the thousand still runs its checks")
        (is (= 100 ((ks 11) (rec/seal (writing 2r110000000000 100)))))
        (is (= 1000 @builds)))
      (finally (remove-ns (ns-name n))))))

;;; Selecting by a source whose var holds another function than when the type was defined.

(defn allowed [ks] (zipmap ks (repeat true)))

(rec/defchecks permitted [who]
  rec/checks
  (who-allowed [] (rec/fetch allowed who)))

(rec/defproven ByName [id]
  permitted
  (who [] id)
  rec/checks
  (may [] (rec/fetch allowed id)))

(rec/defproven ByVar [id]
  rec/checks
  (may-var [] (rec/fetch #'allowed id)))

(def ^:private refuse-all (fn [ks] (zipmap ks (repeat false))))

(defn- failed [report] (set (keys (:failed report))))

(deftest fetching-selects-by-the-source-s-var-or-what-it-holds-now
  (let [by-name (->ByName 1)
        by-var (->ByVar 1)
        ids #{::may ::who-allowed}]
    (doseq [source [allowed #'allowed]]
      (is (= ids (rec/checks-of (rec/fetching source) ByName)))
      (is (= #{::may-var} (rec/checks-of (rec/fetching source) ByVar)))
      (is (true? (rec/recheck by-name (rec/fetching source)))))
    (with-redefs [allowed refuse-all]
      (doseq [source [allowed #'allowed]]
        (is (= ids (failed (rec/recheck by-name (rec/fetching source)))))
        (is (= #{::may-var} (failed (rec/recheck by-var (rec/fetching source)))))))))

(deftest a-kept-selection-by-source-still-selects-once-the-source-is-defined-again
  (let [by-name (->ByName 1)
        ids #{::may ::who-allowed}]
    (doseq [sel [(rec/fetching allowed) (rec/fetching #'allowed)]]
      (with-redefs [allowed refuse-all]
        (is (= ids (failed (rec/recheck by-name sel))))))))

(defn primary [ks] (zipmap ks (repeat true)))
(defn backup [ks] (zipmap ks (repeat true)))
(def active #'primary)

(rec/defchecks admitted [who]
  rec/checks
  (who-admitted [] (rec/fetch active who)))

(rec/defproven Through [id]
  admitted
  (who [] id)
  rec/checks
  (by-name [] (rec/fetch active id))
  (by-var [] (rec/fetch #'active id)))

(deftest a-source-var-that-holds-a-var-is-followed-to-what-it-leads-to-now
  (let [v (->Through 1)
        ids #{::who-admitted ::by-name ::by-var}
        selected #(rec/checks-of (rec/fetching %) Through)]
    (doseq [source [#'active #'primary primary]]
      (is (= ids (selected source))))
    (is (= #{} (selected backup)))
    (testing "a recheck by the function finds that it now refuses"
      (with-redefs [primary refuse-all]
        (is (= ids (failed (rec/recheck v (rec/fetching primary)))))))
    (testing "once the var holds another var"
      (with-redefs [active #'backup, backup refuse-all]
        (is (= ids (failed (rec/recheck v (rec/fetching backup)))))
        (is (= #{} (selected primary)))
        (is (= ids (failed (rec/recheck v (rec/except rec/every (rec/fetching primary))))))
        (is (= #{::who-admitted ::by-name} (selected #'primary))
            "the var held when a check was defined selects the check that names its source by a symbol")))))

(def ^:private round-again nil)

(deftest a-source-var-that-leads-back-to-itself-is-followed-once
  (with-redefs [active #'round-again, round-again #'active]
    (is (= #{::who-admitted ::by-name ::by-var} (rec/checks-of (rec/fetching #'round-again) Through)))
    (is (= #{} (rec/checks-of (rec/fetching backup) Through)))))

(deftest the-missing-fields-of-a-check-by-source-follow-the-source-s-var
  (let [other (fn [ks] (zipmap ks (repeat true)))]
    (doseq [sel [(rec/fetching other) (rec/union (rec/fetching other))]
            :let [missing #(:missing (rec/check (rec/draft ByName) sel))]]
      (is (nil? (missing)))
      (with-redefs [allowed other]
        (is (= #{::id} (missing))))
      (is (nil? (missing))))))

(rec/defproven-in Entry [id]
  rec/checks
  (may-enter [] (rec/fetch allowed id)))

(deftest a-seal-by-source-follows-the-source-s-var
  (let [other (fn [ks] (zipmap ks (repeat true)))
        sel (rec/fetching other)
        nested [(rec/union sel) (rec/except sel rec/pure)]]
    (is (every? #(rec/selects-nothing? % Entry) (cons sel nested)))
    (is (= :recognitum/selects-nothing
           (try (rec/seal (->Entry 1) sel) nil (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))
    (with-redefs [allowed other]
      (is (not-any? #(rec/selects-nothing? % Entry) (cons sel nested)))
      (is (rec/proves? (rec/seal (->Entry 1) sel) sel)))
    (is (rec/selects-nothing? sel Entry))))
