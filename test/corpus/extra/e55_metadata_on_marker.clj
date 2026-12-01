;; extra: a concern's id as a key on rec/checks, where the macros do not read it, is refused; on a protocol's head, which is no checks section, it is a key like any other, and ignored.
;; expect {:report [{:at [9 4] :level :error :names "^::permission on rec/checks"
;;                    :kondo "^::permission on rec/checks: a check's concerns and :override are read on its clause or on its name, as in ^::permission (name [waits] body)"}]
;;         :cold :same}
(ns extra.e55-metadata-on-marker (:require [recognitum.core :as rec]))
(rec/defconcern permission "Checks on the voter's rights.")
(defprotocol Labelled (label [x]))
(rec/defproven-in Ballot [id]
  ^::permission rec/checks (never [] (= id :never))
  ^::permission Labelled (label [_] "ballot"))
