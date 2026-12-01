;; extra: a concern whose docstring is a symbol: the macros refuse it, and the symbol is linted as code, so a symbol that names nothing is reported.
;; expect {:report [{:at [6 23] :level :error :names "defconcern takes a name and a docstring"
;;                    :kondo "Unresolved symbol: no-such-docstring"}]
;;         :cold :same}
(ns extra.e88-concern-doc-not-a-string (:require [recognitum.core :as rec]))
(rec/defconcern audit no-such-docstring)
