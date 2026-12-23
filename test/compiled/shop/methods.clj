(ns shop.methods
  "Methods of a multimethod that dispatches on the types' classes."
  (:require
   [shop.loaf])
  (:import
   [shop.loaf Crumb Loaf]))

(defmulti kind class)
(defmethod kind Loaf [_] :loaf)
(defmethod kind Crumb [_] :crumb)
