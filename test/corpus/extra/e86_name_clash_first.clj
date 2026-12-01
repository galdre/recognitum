;; extra: a type with two fields that each have the id of a concern: the first of them is reported, as the macros refuse it.
;; expect {:report [{:at [8 26] :level :error :names "the field audit of Flask has the id of a concern"
;;                    :kondo "the field audit of Flask has the id of a concern, :extra.e86-name-clash-first/audit: a concern, a check and a field of one namespace do not share a name. Rename the field or the concern"}]
;;         :cold :same}
(ns extra.e86-name-clash-first (:require [recognitum.core :as rec]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defproven-in Flask [audit shop]
  rec/checks (named [] (some? audit)))
