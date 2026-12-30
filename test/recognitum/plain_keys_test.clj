(ns recognitum.plain-keys-test
  "A type whose name is marked `^:plain-keys` keeps its fields under keywords with no namespace.
  The ids of its checks stay keywords in the namespace that defines it."
  (:require
   [clojure.test :refer [deftest is]]
   [recognitum.core :as rec]))

(rec/defchecks priced [price]
  rec/checks
  (price-positive [] (pos? price)))

(rec/defproven ^:plain-keys Bun [kind grams ^:optional price]
  ^{:when-extant price}
  priced
  (price [] price)

  rec/checks
  (kind  [] (string? kind))
  (grams [] (pos-int? grams))
  (light [grams] (<= grams 100))
  (even-grams [] (even? grams))

  Object
  (toString [_] (str kind ", " grams " g")))

(rec/defproven-in ^:plain-keys Dough [grams ^:optional price]
  ^{:when-extant price}
  priced
  (price [] price)

  rec/checks
  (grams [] (pos-int? grams))
  (^:override recognitum.plain-keys-test/price-positive [] (<= 0 price)))

(def ^:private bun (map->Bun {:kind "rye" :grams 80}))

(defn- thrown
  "The ex-data of what calling `f` throws, or nil where `f` returns."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- refusal
  "The `:message` of the refusal of `form`, evaluated in this namespace, or nil when it is accepted."
  [form]
  (try (binding [*ns* (the-ns 'recognitum.plain-keys-test)] (eval form)) nil
       (catch clojure.lang.Compiler$CompilerException e (:message (ex-data (ex-cause e))))))

(deftest values-read-as-maps-with-plain-keys
  (is (= {:kind "rye" :grams 80} bun (dissoc (->Bun "rye" 80 5) :price)))
  (is (= "rye, 80 g" (str bun)))
  (is (= "#recognitum.plain-keys-test/Bun {:kind \"rye\", :grams 80}" (pr-str bun)))
  (is (= #{::grams} (:keys (thrown #(assoc bun ::grams 80))))))

(deftest check-ids-stay-in-the-namespace
  (is (= #{::kind ::grams ::light ::even-grams ::price-positive} (rec/checks-of rec/every Bun)))
  (is (= #{::grams ::light ::even-grams} (rec/checks-of (rec/reading :grams) Bun)))
  (is (= #{::price-positive} (rec/checks-of (rec/reading :price) Dough)) "an override keeps the bundle check's id"))

(deftest writes-run-the-checks-that-read-the-key
  (is (rec/sealed? (assoc bun :grams 90 :price 3)))
  (is (= #{::light} (set (keys (:failed (thrown #(assoc bun :grams 102)))))))
  (is (= #{::price-positive} (set (keys (:failed (thrown #(assoc bun :price -3)))))))
  (is (= #{::light ::even-grams} (set (:blocked (thrown #(assoc bun :grams "80")))))
      "a check waits on the shape check of a field it reads, whether or not the wait is written"))

(deftest absent-fields-are-named-by-their-keys
  (is (= #{:grams :kind} (:missing (thrown #(map->Bun {})))))
  (is (= {:absent :grams} (get-in (rec/probe Bun {:kind "rye"} rec/every) [:failed ::grams :data]))))

(deftest unsealed-values-remember-by-plain-keys
  (let [d (map->Dough {:grams 500})]
    (is (true? (rec/check d rec/every)))
    (is (true? (rec/proves? (assoc d :price 0) ::grams)))
    (is (false? (rec/proves? (assoc d :grams 600) ::grams)))))

;; These types have no shape check, whose id would clash whatever the field's key.
(deftest a-field-and-a-concern-do-not-share-a-name
  (is (nil? (refusal '(rec/defproven ^:plain-keys Tin [width] rec/checks))))
  (is (re-find #"width is the name of a field of" (str (refusal '(rec/defconcern width "How wide.")))))
  (is (nil? (refusal '(rec/defconcern origin "Where it is from."))))
  (is (re-find #"the field origin of Tray has the id of a concern"
               (str (refusal '(rec/defproven ^:plain-keys Tray [origin] rec/checks))))))
