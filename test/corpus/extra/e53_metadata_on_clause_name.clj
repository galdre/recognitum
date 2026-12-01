;; extra: a concern's id as a key on a clause's name: the check carries the concern.
;; expect {:report []
;;         :cold :same}
(ns extra.e53-metadata-on-clause-name (:require [recognitum.core :as rec]))
(rec/defconcern permission "Checks on the voter's rights.")
(rec/defproven-in Ballot [id]
  rec/checks (^::permission never [] (= id :never)))
