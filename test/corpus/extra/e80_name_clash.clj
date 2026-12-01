;; extra: a concern and a field or a check of a type under one name, in one file: a type whose field or own check has the id of a concern defined before it, and a concern defined after a type with a check or a field of its name. A referred concern collides with nothing.
;; expect {:report [{:at [15 63] :level :warning :names "namespace app.perms is required but never used"
;;                    :kondo "namespace app.perms is required but never used"}
;;                  {:at [15 81] :level :warning :names "#'app.perms/permission is referred but never used"
;;                    :kondo "#'app.perms/permission is referred but never used"}
;;                  {:at [18 33] :level :error :names "the field shop of Potion has the id of a concern, :extra.e80-name-clash/shop"
;;                    :kondo "the field shop of Potion has the id of a concern, :extra.e80-name-clash/shop: a concern, a check and a field of one namespace do not share a name. Rename the field or the concern"}
;;                  {:at [21 15] :level :error :names "the check audit of Order has the id of a concern, :extra.e80-name-clash/audit"
;;                    :kondo "the check audit of Order has the id of a concern, :extra.e80-name-clash/audit: a concern, a check and a field of one namespace do not share a name. Rename the check or the concern"}
;;                  {:at [26 17] :level :error :names "heavy is the name of a check of extra.e80-name-clash/Crate, :extra.e80-name-clas"
;;                    :kondo "heavy is the name of a check of extra.e80-name-clash/Crate, :extra.e80-name-clash/heavy: a concern, a check and a field of one namespace do not share a name. Rename the concern or the check"}
;;                  {:at [27 17] :level :error :names "weight is the name of a field of extra.e80-name-clash/Crate, :extra.e80-name-cla"
;;                    :kondo "weight is the name of a field of extra.e80-name-clash/Crate, :extra.e80-name-clash/weight: a concern, a check and a field of one namespace do not share a name. Rename the concern or the field"}]
;;         :cold :same}
(ns extra.e80-name-clash (:require [recognitum.core :as rec] [app.perms :refer [permission]]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defproven-in Potion [label shop]
  rec/checks (named [] (string? label)))
(rec/defproven-in Order [cost]
  rec/checks (audit [] (some? cost)))
(rec/defproven-in Grant [cost]
  rec/checks (permission [] (some? cost)))
(rec/defproven-in Crate [weight]
  rec/checks (heavy [] (pos? weight)))
(rec/defconcern heavy "A concern named after a check of a type above.")
(rec/defconcern weight "A concern named after a field of a type above.")
(rec/defconcern light "A concern no type uses.")
