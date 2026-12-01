;; extra: ::name where name is a concern that :refer :all brings in, in the value of :concerns and as a key: the hook knows it only from the cache; cold, clj-kondo cannot resolve the name in the value, and the key is not judged. The right spellings are not reported.
;; expect {:report [{:at [12 96] :level :warning :names "use alias or :refer [permission]"
;;                    :kondo "use alias or :refer [permission]"}
;;                  {:at [15 15] :level :error :names "::permission in the :concerns of moves is not the id of a concern"
;;                    :kondo "::permission in the :concerns of moves is not the id of a concern: permission here is the concern app.perms/permission, whose id is :app.perms/permission. Write permission or :app.perms/permission"}
;;                  {:at [16 4] :level :error :names "^::permission on keyed is not the id of a concern"
;;                    :kondo "^::permission on keyed is not the id of a concern: permission here is the concern app.perms/permission, whose id is :app.perms/permission. Write ^:app.perms/permission or ^{:concerns #{permission}}"}]
;;         :cold [{:at [12 96] :level :warning :names "use alias or :refer"
;;                  :kondo "use alias or :refer"}
;;                {:at [15 15] :level :error :names "Unresolved symbol"
;;                  :kondo "Unresolved symbol: permission"}]}
(ns extra.e71-referred-keyword-refer-all (:require [recognitum.core :as rec] [app.perms :refer :all]))
(rec/defproven-in Ballot [voter]
  rec/checks
  ^{:concerns ::permission} (moves [] (some? voter))
  ^::permission (keyed [] (some? voter))
  ^{:concerns #{permission :app.perms/permission}} (fine [] (some? voter)))
