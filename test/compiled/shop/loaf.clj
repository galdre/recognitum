(ns shop.loaf
  "Types of a program that recognitum.compiled-test compiles ahead of time."
  (:require
   [recognitum.core :as rec]
   [shop.protocol :refer [Many Weighed]]))

(rec/defproven Loaf [weight ^:optional seeds]
  rec/checks
  (weight [] (pos-int? weight))
  (seeds [] (keyword? seeds))
  (seeds-fit [] (rec/when-extant seeds (< 100 weight)))

  Weighed
  (grams [_] weight)
  (plus [_ y] (+ weight y))

  Many
  (m1 [_] 1) (m2 [_] 2) (m3 [_] 3) (m4 [_] 4) (m5 [_] 5) (m6 [_] 6) (m7 [_] 7) (m8 [_] 8)
  (m9 [_] 9) (m10 [_] 10) (m11 [_] 11) (m12 [_] 12)

  Comparable
  (compareTo [_ other] (compare weight (::weight other)))

  Object
  (toString [_] (str "a loaf of " weight " g")))

(rec/defproven-in Crumb [size]
  rec/checks
  (size [] (pos-int? size))

  Weighed
  (grams [_] size))

;; one type defined twice, of two shapes, and one defined twice in the same shape
(rec/defproven Tin [width] rec/checks (width [] (int? width)))
(rec/defproven Tin [width depth] rec/checks (width [] (int? width)) (depth [] (int? depth)))

(rec/defproven Bag [size] rec/checks (size [] (int? size)))
(rec/defproven Bag [size] rec/checks (size [] (pos-int? size)))

(defn made-again
  "Defines a type of one name at each call; answers its constructor and its class."
  []
  (let [c (rec/defproven Again [n] rec/checks (n [] (int? n)))]
    [->Again c]))

;; made as the namespace loads, so that compiling the namespace writes the type's class file
(def first-made (made-again))
