;; extra: an override clause named by a bound bundle's var, which waits on an own check that waits on the bundle: the macros refuse it. Warm, the hook knows the bundle's checks and reports the override; cold, it reports the cycle of the waits the clauses list.
;; expect {:report [{:at [10 15] :level :error :names "cast-into-box"
;;                    :kondo "perms/cast-into-box is not a check of any bundle bound here"}]
;;         :cold [{:at [10 15] :level :error :names "cast-into-box"
;;                    :kondo "the waits form a cycle: perms/cast-into-box -> counted -> perms/cast-into-box"}]}
(ns extra.e90-override-named-by-a-bundle (:require [recognitum.core :as rec] [app.perms :as perms]))
(rec/defproven-in Ballot [voter box]
  perms/cast-into-box (voter [] voter) (ballot-box-id [] box)
  rec/checks
  ^:override (perms/cast-into-box [counted] true)
  (counted [perms/cast-into-box] (some? voter)))
