;; extra: a concern written on each of a clause and its name, reported at the first entry on the clause, with each entry shown as the macros write it: ^::k for a key whose value is true, ^{::k v} for any other value.
;; expect {:report [{:at [14 4] :level :error :names "the concerns of gathered are written on both the clause"
;;                    :kondo "the concerns of gathered are written on both the clause, as ^::audit ^{:concerns #{audit}}, and its name, as ^::shop: write them in one place"}
;;                  {:at [15 5] :level :error :names "the concerns of keyed-false are written on both the clause"
;;                    :kondo "the concerns of keyed-false are written on both the clause, as ^{::audit false}, and its name, as ^::shop: write them in one place"}
;;                  {:at [16 5] :level :error :names "the concerns of keyed-true are written on both the clause"
;;                    :kondo "the concerns of keyed-true are written on both the clause, as ^::audit, and its name, as ^::shop: write them in one place"}]
;;         :cold :same}
(ns extra.e84-written-twice-shown (:require [recognitum.core :as rec]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defproven-in Flask [label]
  rec/checks
  ^::audit ^{:concerns #{audit}} (^::shop gathered [] (some? label))
  ^{::audit false} (^::shop keyed-false [] (some? label))
  ^{::audit true} (^::shop keyed-true [] (some? label)))
