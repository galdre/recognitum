;; extra: a concern's symbol, its id or a set holding one, written right after a clause's waits with more forms after it, in a bundle's check, an input clause and an own check, as after a docstring or as the last form of a longer body: each is a form of the body, and the check carries no concern for it. Nothing is reported.
;; expect {:report []
;;         :cold :same}
(ns extra.e68-misplaced-flag-cljc (:require [recognitum.core :as rec] [app.perms :refer [permission]]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defchecks potion-checks [cost]
  rec/checks
  (costed [] audit "a potion has a cost" (some? cost))
  (counted [] (some? cost)))
(rec/defproven-in Potion [label cost]
  potion-checks (cost [] ::shop cost)
  rec/checks
  (named [] "a potion has a label" shop (string? label))
  (labelled [] ::audit "a label is text" (string? label))
  (priced [] #{shop 1} (pos? cost))
  (sold [] shop audit (some? cost))
  (allowed [] app.perms/permission (some? label))
  (moved [] permission (some? label))
  (last-form [] (some? label) ::shop))
