;; extra: a map as the value of :concerns, on a clause and on its name; and :concerns, :override or a concern's id written where the macros do not read them: on rec/checks of a bundle, on a binding's head, on an input clause, its name and its waits, and on a check's waits. Other keys there are ignored.
;; expect {:report [{:at [25 5] :level :error :names "^{:concerns #{audit}} on rec/checks"
;;                    :kondo "^{:concerns #{audit}} on rec/checks: a check's concerns and :override are read on its clause or on its name, as in ^{:concerns #{audit}} (name [waits] body)"}
;;                  {:at [28 4] :level :error :names "^::shop on the binding of potion-checks"
;;                    :kondo "^::shop on the binding of potion-checks: a check's concerns and :override are read on its clause or on its name, as in ^::shop (name [waits] body)"}
;;                  {:at [29 5] :level :error :names "^{:concerns #{audit}} on input clause cost of potion-checks"
;;                    :kondo "^{:concerns #{audit}} on input clause cost of potion-checks: an input clause takes no concern and no :override"}
;;                  {:at [31 15] :level :error :names "^{:concerns {shop true}} on the clause named"
;;                    :kondo "^{:concerns {shop true}} on the clause named: the value of :concerns is a concern or a collection of concerns other than a map, as in ^{:concerns #{shop}}"}
;;                  {:at [32 16] :level :error :names "^{:concerns {:a 1}} on the name of labelled"
;;                    :kondo "^{:concerns {:a 1}} on the name of labelled: the value of :concerns is a concern or a collection of concerns other than a map, as in ^{:concerns #{:a}}"}
;;                  {:at [33 13] :level :error :names "^{:concerns #{shop}} on the waits of priced"
;;                    :kondo "^{:concerns #{shop}} on the waits of priced: a check's concerns and :override are read on its clause or on its name, as in ^{:concerns #{shop}} (priced [waits] body)"}
;;                  {:at [34 10] :level :error :names "^::audit on the waits of sold"
;;                    :kondo "^::audit on the waits of sold: a check's concerns and :override are read on its clause or on its name, as in ^::audit (sold [waits] body)"}
;;                  {:at [37 19] :level :error :names "^:override on the name of input clause cost of potion-checks"
;;                    :kondo "^:override on the name of input clause cost of potion-checks: an input clause takes no concern and no :override"}
;;                  {:at [40 24] :level :error :names "^::shop on the waits of input clause cost of potion-checks"
;;                    :kondo "^::shop on the waits of input clause cost of potion-checks: an input clause takes no concern and no :override"}]
;;         :cold :same}
(ns extra.e79-concerns-form-and-misplaced-cljc (:require [recognitum.core :as rec]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defchecks potion-checks [cost]
  ^{:concerns #{audit}} rec/checks
  (counted [] (some? cost)))
(rec/defproven-in Potion [label cost]
  ^::shop potion-checks
  ^{:concerns #{audit}} (cost [] cost)
  rec/checks
  ^{:concerns {shop true}} (named [] (string? label))
  (^{:concerns {:a 1}} labelled [] (string? label))
  (priced ^{:concerns #{shop}} [] (some? cost))
  (sold ^::audit [] (some? cost))
  (^{:user/note "kept"} kept ^{:user/note "waits"} [] (some? cost)))
(rec/defproven-in Order [cost]
  potion-checks (^:override cost [] cost)
  rec/checks (paid [] (some? cost)))
(rec/defproven-in Crate [cost]
  potion-checks (cost ^::shop [] cost)
  rec/checks (packed [] (some? cost)))
