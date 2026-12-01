;; extra: a keyword of no namespace right after the waits is a body form, and :override on a bundle's check is refused.
;; expect {:report [{:at [9 26] :level :error :names ":override on always"
;;                    :kondo ":override on always: a bundle's check replaces no check; :override is for a clause of a type that replaces a check of a bound bundle"}]
;;         :cold :same}
(ns extra.e57-unknown-flag (:require [recognitum.core :as rec]))
(rec/defproven-in Ballot [id]
  rec/checks (never [] :permission (= id :never)))
(rec/defchecks ballot-checks [id]
  rec/checks ^:override (always [] (some? id)))
