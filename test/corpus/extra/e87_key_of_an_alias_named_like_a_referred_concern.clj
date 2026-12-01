;; extra: a key ::alias/name, where the namespace of the alias has no var of that name and the file refers a concern of that name from another namespace: the macros ignore the key, and the hook reports nothing.
;; expect {:report []
;;         :kondo [{:at [7 72] :level :warning :names "namespace app.tally is required but never used"
;;                    :kondo "namespace app.tally is required but never used"}]
;;         :cold :same}
(ns extra.e87-key-of-an-alias-named-like-a-referred-concern
  (:require [recognitum.core :as rec] [app.perms :refer [permission]] [app.tally :as tally]))
(rec/defproven-in Flask [label]
  rec/checks
  ^{:concerns #{permission}} (named [] (some? label))
  ^::tally/permission (tallied [] (some? label)))
