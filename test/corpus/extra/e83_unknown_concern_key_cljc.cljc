;; extra: a qualified key on a clause or its name that names no concern of a namespace that defines some: the macros ignore it, so the hook warns, whatever its value, for this namespace and, where the cache knows its concerns, for another. A key of a namespace whose concerns the hook cannot see, a key of no namespace, and the right keys get no warning.
;; expect {:report []
;;         :kondo [{:at [21 77] :level :warning :names "namespace app.perms is required but never used"
;;                    :kondo "namespace app.perms is required but never used"}
;;                  {:at [21 99] :level :warning :names "namespace clojure.string is required but never used"
;;                    :kondo "namespace clojure.string is required but never used"}
;;                  {:at [26 4] :level :warning :names "^::shpo on named names no concern of extra.e83-unknown-concern-key-cljc, whose c"
;;                    :kondo "^::shpo on named names no concern of extra.e83-unknown-concern-key-cljc, whose concerns are audit, shop: the macros ignore the key, so named carries no concern for it"}
;;                  {:at [27 6] :level :warning :names "^::shpo on labelled names no concern of extra.e83-unknown-concern-key-cljc, whos"
;;                    :kondo "^::shpo on labelled names no concern of extra.e83-unknown-concern-key-cljc, whose concerns are audit, shop: the macros ignore the key, so labelled carries no concern for it"}
;;                  {:at [28 4] :level :warning :names "^::perms/permision on priced names no concern of app.perms, whose concerns are p"
;;                    :kondo "^::perms/permision on priced names no concern of app.perms, whose concerns are permission: the macros ignore the key, so priced carries no concern for it"}]
;;         :cold [{:at [21 77] :level :warning :names "namespace app.perms is required but never used"
;;                  :kondo "namespace app.perms is required but never used"}
;;                {:at [21 99] :level :warning :names "namespace clojure.string is required but never used"
;;                  :kondo "namespace clojure.string is required but never used"}
;;                {:at [26 4] :level :warning :names "^::shpo on named names no concern of extra.e83-unknown-concern-key-cljc, whose c"
;;                  :kondo "^::shpo on named names no concern of extra.e83-unknown-concern-key-cljc, whose concerns are audit, shop: the macros ignore the key, so named carries no concern for it"}
;;                {:at [27 6] :level :warning :names "^::shpo on labelled names no concern of extra.e83-unknown-concern-key-cljc, whos"
;;                  :kondo "^::shpo on labelled names no concern of extra.e83-unknown-concern-key-cljc, whose concerns are audit, shop: the macros ignore the key, so labelled carries no concern for it"}]}
(ns extra.e83-unknown-concern-key-cljc (:require [recognitum.core :as rec] [app.perms :as perms] [clojure.string :as unseen]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defconcern shop "What the shop needs before it sells a potion.")
(rec/defproven-in Potion [label cost]
  rec/checks
  ^::shpo (named [] (string? label))
  (^{::shpo false} labelled [] (string? label))
  ^::perms/permision (priced [] (some? cost))
  ^::unseen/anything (sold [] (some? cost))
  ^:shop ^{:concern #{shop}} ^:user/note (kept [] (some? cost))
  ^::shop ^::audit (fine [] (some? cost)))
