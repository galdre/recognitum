;; extra: a concern right after an input clause's waits, with more forms after it: a form of the input clause's body, and nothing is reported.
;; expect {:report []
;;         :cold :same}
(ns extra.e56-flag-on-input-clause (:require [recognitum.core :as rec]))
(rec/defconcern permission "Checks on the voter's rights.")
(rec/defchecks cast-into-box [voter]
  rec/checks (may-cast [] (some? voter)))
(rec/defproven-in Ballot [owner]
  cast-into-box
  (voter [] ::permission owner)
  rec/checks (owned [] (some? owner)))
