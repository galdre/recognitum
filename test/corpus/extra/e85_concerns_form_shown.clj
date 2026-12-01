;; extra: a map as the value of :concerns, with keys that are all concerns' symbols and with no keys: the message shows the set to write only for the first. Keys of a check's concerns on its waits are reported at the first of them.
;; expect {:report [{:at [14 15] :level :error :names "on the clause mapped"
;;                    :kondo "^{:concerns {audit true shop true}} on the clause mapped: the value of :concerns is a concern or a collection of concerns other than a map, as in ^{:concerns #{audit shop}}"}
;;                  {:at [15 15] :level :error :names "on the clause emptied"
;;                    :kondo "^{:concerns {}} on the clause emptied: the value of :concerns is a concern or a collection of concerns other than a map"}
;;                  {:at [16 13] :level :error :names "on the waits of stocked"
;;                    :kondo "^::audit ^::shop on the waits of stocked: a check's concerns and :override are read on its clause or on its name, as in ^::audit ^::shop (stocked [waits] body)"}]
;;         :cold :same}
(ns extra.e85-concerns-form-shown (:require [recognitum.core :as rec]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defproven-in Flask [label]
  rec/checks
  ^{:concerns {audit true shop true}} (mapped [] (some? label))
  ^{:concerns {}} (emptied [] (some? label))
  (stocked ^::audit ^::shop [] (some? label)))
