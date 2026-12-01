;; extra: a concern's id as a key on a clause: the check carries the concern.
;; expect {:report []
;;         :cold :same}
(ns extra.e58-metadata-on-clause (:require [recognitum.core :as rec]))
(rec/defconcern permission "Checks on the voter's rights.")
(rec/defproven-in Ballot [id]
  rec/checks ^::permission (never [] (= id :never)))
