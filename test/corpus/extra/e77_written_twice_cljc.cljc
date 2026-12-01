;; extra: a key the macros read written on both a clause and its name, whatever the two values: :concerns, :override, and a concern's id, of this namespace or, where the cache knows it for a concern, of another. A concern written on each of the clause and its name is refused too, in any spellings. Cold, the key of another namespace is not judged: beside a concern in the other place it is not reported, and neither is a key of a namespace that defines no concern.
;; expect {:report [{:at [36 5] :level :error :names ":concerns is written on both the clause named and its name"
;;                    :kondo ":concerns is written on both the clause named and its name: write it in one place"}
;;                  {:at [37 4] :level :error :names "::audit is written on both the clause labelled and its name"
;;                    :kondo "::audit is written on both the clause labelled and its name: write it in one place"}
;;                  {:at [38 4] :level :error :names ":override is written on both the clause extra.e77-written-twice-cljc/counted and"
;;                    :kondo ":override is written on both the clause extra.e77-written-twice-cljc/counted and its name: write it in one place"}
;;                  {:at [39 4] :level :error :names "the concerns of apart are written on both the clause, as ^::audit"
;;                    :kondo "the concerns of apart are written on both the clause, as ^::audit, and its name, as ^{:concerns #{shop}}: write them in one place"}
;;                  {:at [40 4] :level :error :names "the concerns of keyed are written on both the clause, as ^::audit"
;;                    :kondo "the concerns of keyed are written on both the clause, as ^::audit, and its name, as ^::shop: write them in one place"}
;;                  {:at [41 4] :level :error :names "::perms/permission is written on both the clause unseen and its name"
;;                    :kondo "::perms/permission is written on both the clause unseen and its name: write it in one place"}
;;                  {:at [42 4] :level :error :names "the concerns of beside are written on both the clause, as ^::perms/permission"
;;                    :kondo "the concerns of beside are written on both the clause, as ^::perms/permission, and its name, as ^::shop: write them in one place"}]
;;         :cold [{:at [28 71] :level :warning :names "namespace app.perms is required but never used"
;;                  :kondo "namespace app.perms is required but never used"}
;;                {:at [36 5] :level :error :names ":concerns is written on both the clause named and its name"
;;                  :kondo ":concerns is written on both the clause named and its name: write it in one place"}
;;                {:at [37 4] :level :error :names "::audit is written on both the clause labelled and its name"
;;                  :kondo "::audit is written on both the clause labelled and its name: write it in one place"}
;;                {:at [38 4] :level :error :names ":override is written on both the clause extra.e77-written-twice-cljc/counted and"
;;                  :kondo ":override is written on both the clause extra.e77-written-twice-cljc/counted and its name: write it in one place"}
;;                {:at [39 4] :level :error :names "the concerns of apart are written on both the clause, as ^::audit"
;;                  :kondo "the concerns of apart are written on both the clause, as ^::audit, and its name, as ^{:concerns #{shop}}: write them in one place"}
;;                {:at [40 4] :level :error :names "the concerns of keyed are written on both the clause, as ^::audit"
;;                  :kondo "the concerns of keyed are written on both the clause, as ^::audit, and its name, as ^::shop: write them in one place"}]}
(ns extra.e77-written-twice-cljc (:require [recognitum.core :as rec] [app.perms :as perms]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defchecks potion-checks [cost]
  rec/checks (counted [] (some? cost)))
(rec/defproven-in Potion [label cost]
  potion-checks (cost [] cost)
  rec/checks
  ^{:concerns #{audit}} (^{:concerns #{shop}} named [] (string? label))
  ^::audit (^{::audit false} labelled [] (string? label))
  ^:override (^:override extra.e77-written-twice-cljc/counted [] (some? cost))
  ^::audit (^{:concerns #{shop}} apart [] (some? label))
  ^::audit (^::shop keyed [] (some? label))
  ^::perms/permission (^::perms/permission unseen [] (some? label))
  ^::perms/permission (^::shop beside [] (some? label))
  ^:user/note (^::shop noted [] (some? label)))
