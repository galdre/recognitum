(ns shop.extends
  "A protocol extended to the types' classes from another namespace."
  (:require
   [shop.loaf]
   [shop.protocol :refer [Shown]])
  (:import
   [shop.loaf Crumb Loaf]))

(extend-protocol Shown
  Loaf
  (shown [_] :loaf)
  Crumb
  (shown [_] :crumb))
