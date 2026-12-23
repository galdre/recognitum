;; Loaded from source by the compiled program, once it runs. Its value is what each part
;; answered.
(ns shop.late
  (:require
   [recognitum.core :as rec]
   [shop.loaf :as loaf]
   [shop.protocol :as p]
   [shop.uses :as uses])
  (:import
   [shop.loaf Loaf]))

(rec/defproven Slice [of]
  rec/checks
  (of [] (instance? Loaf of))

  p/Weighed
  (grams [_] (quot (p/grams of) 10)))

(def slice (->Slice (loaf/->Loaf 500 :rye)))
(def before (loaf/->Loaf 500 :rye))

(def answers
  [(instance? Slice slice) (rec/sealed? slice) (p/grams slice) (.grams ^Slice slice) (.grams ^Loaf (::of slice))
   (try (->Slice 1) (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))])

;; the compiled type defined again, in another shape
(in-ns 'shop.loaf)
(clojure.core/eval '(rec/defproven Loaf [weight] rec/checks (weight [] (pos-int? weight))))
(in-ns 'shop.late)

(def after (loaf/->Loaf 500))

[answers
 [(rec/sealed? before) (rec/sealed? after) (identical? (class before) (class after))
  (uses/loaf? before) (uses/loaf? after)
  (try (assoc before ::loaf/weight 1000) (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))
  (::loaf/weight (assoc after ::loaf/weight 1000))]]
