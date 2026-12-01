;; extra: a form between a bundle's inputs and rec/checks: the macros refuse it; the hook reports nothing and defines the bundle's checks.
;; expect {:report [{:at [6 3] :level :error :names "expected rec/checks after the inputs" :tool :compiler}]
;;         :cold :same}
(ns extra.e89-defchecks-form-before-checks (:require [recognitum.core :as rec]))
(rec/defchecks potion-checks [cost]
  stray rec/checks
  (counted [] (some? cost)))
(rec/defproven-in Potion [cost]
  rec/checks (priced [extra.e89-defchecks-form-before-checks/counted] (some? cost)))
