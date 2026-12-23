(ns shop.uses
  "Code that names the types' classes from another namespace."
  (:require
   [recognitum.core :as rec]
   [shop.loaf :as loaf])
  (:import
   [shop.loaf Bag Crumb Loaf Tin]))

(defn loaf? [x] (instance? Loaf x))
(defn crumb? [x] (instance? Crumb x))
(defn tin? [x] (instance? Tin x))
(defn bag? [x] (instance? Bag x))
(defn hinted [x] (.grams ^Loaf x))
(defn hinted-crumb [^Crumb x] (.grams x))
(defn drafted [m] (rec/seal (into (rec/draft Loaf) m)))
