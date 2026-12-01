;; extra: a check whose whole body is a concern: its symbol, its id, a set holding one, after a docstring, as the last of several forms, in an override and in a bundle's check; ::permission, alone or in a set, where permission is a concern this namespace refers; and a concern of another namespace. Each is accepted: the concern is the body's value, the check carries none and fails whenever it runs. Nothing is reported.
;; expect {:report []
;;         :kondo [{:at [6 97] :level :warning :names "#'app.perms/permission is referred but never used"
;;                    :kondo "#'app.perms/permission is referred but never used"}]
;;         :cold :same}
(ns extra.e73-concern-as-whole-body-cljc (:require [recognitum.core :as rec] [app.perms :refer [permission]]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defchecks potion-checks [cost]
  rec/checks
  (costed [] "a potion has a cost" audit)
  (counted [] (some? cost)))
(rec/defproven-in Potion [label cost]
  potion-checks (cost [] shop)
  rec/checks
  (named [] shop)
  (labelled [] ::audit)
  (priced [] #{shop 1})
  (sold [] "a sold potion" shop)
  (kept [] "a kept potion" shop audit)
  ^:override (extra.e73-concern-as-whole-body-cljc/counted [] shop)
  (moved [] ::permission)
  (allowed [] "the seller may sell it" #{::permission})
  (sent [] app.perms/permission)
  (filed [] :app.perms/permission))
