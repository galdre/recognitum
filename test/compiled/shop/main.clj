(ns shop.main
  "Runs the program and prints what each part answered, as one map."
  (:gen-class)
  (:require
   [recognitum.core :as rec]
   [shop.extends]
   [shop.loaf :as loaf]
   [shop.methods :as methods]
   [shop.protocol :as p]
   [shop.uses :as uses]))

(defn- error-of
  "What `f` returns, or the `:error` of what it throws, or the class of that where it has none."
  [f]
  (try (f) (catch Throwable e (or (:error (ex-data e)) (symbol (.getName (class e)))))))

(defn results []
  (let [l (loaf/->Loaf 500 :rye)
        c (loaf/->Crumb 3)
        [make-1 class-1] (loaf/made-again)
        v1 (make-1 1)
        [make-2 class-2] (loaf/made-again)
        v2 (make-2 2)]
    {:instance        [(uses/loaf? l) (uses/loaf? c) (uses/loaf? {}) (uses/crumb? c)]
     :hint            [(error-of #(uses/hinted l)) (error-of #(uses/hinted-crumb c))]
     :extended        [(error-of #(p/shown l)) (error-of #(p/shown c))]
     :multimethod     [(error-of #(methods/kind l)) (error-of #(methods/kind c))]
     :own-methods     [(p/grams l) (p/plus l 1) (str l) (compare l (loaf/->Loaf 600 :rye))
                       (mapv #(% l) [p/m1 p/m2 p/m3 p/m4 p/m5 p/m6 p/m7 p/m8 p/m9 p/m10 p/m11 p/m12])]
     :sealed          [(rec/sealed? l) (rec/sealed? c) (rec/sealed? (uses/drafted {::loaf/weight 7}))]
     :refused         [(error-of #(loaf/->Loaf -1 :rye))
                       (try (loaf/->Loaf 50 :rye) (catch Exception e (first (re-seq #"seeds-fit" (ex-message e)))))
                       (error-of #(uses/drafted {::loaf/weight 0}))]
     :write           [(let [w (assoc l ::loaf/weight 200)] [(rec/sealed? w) (uses/loaf? w) (::loaf/weight w)])
                       (error-of #(assoc l ::loaf/weight 50))
                       (error-of #(into l {::loaf/weight 50}))
                       (error-of #(dissoc l ::loaf/weight))]
     :proven-in       [(rec/proves? c rec/every) (some? (rec/check c rec/every)) (rec/proves? c rec/every)
                       (rec/sealed? c)]
     :printed         (binding [*print-namespace-maps* false] [(pr-str l) (pr-str c)])
     :defined-twice   [(uses/tin? (loaf/->Tin 1 2)) (error-of #(loaf/->Tin 1 nil))
                       (uses/bag? (loaf/->Bag 1)) (error-of #(loaf/->Bag 0))]
     :redefined       [(identical? class-1 class-2) (instance? class-1 v1) (instance? class-1 v2) (instance? class-2 v2)
                       (rec/sealed? v1) (rec/sealed? v2) (error-of #(make-1 3))]}))

(defn -main [& [source]]
  (prn (cond-> (results)
         source (assoc :source (load-file source)))))
