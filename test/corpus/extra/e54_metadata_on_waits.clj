;; extra: a concern's id as a key on a clause's waits: the macros read none there, and refuse it.
;; expect {:report [{:at [8 22] :level :error :names "^::permission on the waits of never"
;;                    :kondo "^::permission on the waits of never: a check's concerns and :override are read on its clause or on its name, as in ^::permission (never [waits] body)"}]
;;         :cold :same}
(ns extra.e54-metadata-on-waits (:require [recognitum.core :as rec]))
(rec/defconcern permission "Checks on the voter's rights.")
(rec/defchecks ballot-checks [id]
  rec/checks (never ^::permission [] (= id :never)))
