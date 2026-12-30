;; extra: a type whose name is marked ^:plain-keys, read and written by keys with no namespace: nothing is reported.
;; expect {:report []
;;         :cold :same}
(ns extra.e91-plain-keys (:require [recognitum.core :as rec]))
(rec/defproven ^:plain-keys Bun [grams ^:optional seeds]
  rec/checks
  (grams [] (pos-int? grams))
  (seeds [] (set? seeds))
  (light [grams] (<= grams 100)))
(defn heavier [bun] (let [{:keys [grams]} bun] (assoc bun :grams (inc grams))))
(heavier (map->Bun {:grams 80}))
