;; extra: ::name where name is a var the ns form refers from another namespace, in the value of :concerns or as a key on a clause or its name: a concern, alone or in a set, a bundle, and clojure.core's count; the key whatever its value. With the cache, the message names the concern's right spellings; cold, the hook knows the key's var for a concern only from the cache, and it neither reports nor warns of the key. The right spellings, the symbol, the full keyword and the keyword through the alias, are not reported.
;; expect {:report [{:at [34 15] :level :error :names "::permission in the :concerns of moves is not the id of a concern"
;;                    :kondo "::permission in the :concerns of moves is not the id of a concern: permission here is the concern app.perms/permission, whose id is :app.perms/permission. Write permission or :app.perms/permission"}
;;                  {:at [35 25] :level :error :names "::permission in the :concerns of counted is not the id of a concern"
;;                    :kondo "::permission in the :concerns of counted is not the id of a concern: permission here is the concern app.perms/permission, whose id is :app.perms/permission. Write permission or :app.perms/permission"}
;;                  {:at [36 16] :level :error :names "::cast-into-box in the :concerns of casts is not the id of a concern"
;;                    :kondo "::cast-into-box in the :concerns of casts is not the id of a concern: cast-into-box here is app.perms/cast-into-box, a var of another namespace, and a concern's keyword is its own id. Where app.perms/cast-into-box is a concern, write cast-into-box or :app.perms/cast-into-box"}
;;                  {:at [37 17] :level :error :names "::count in the :concerns of counts names no concern that rec/defconcern defines"
;;                    :kondo "::count in the :concerns of counts names no concern that rec/defconcern defines: a keyword there is a concern's id"}
;;                  {:at [38 4] :level :error :names "^::permission on keyed is not the id of a concern"
;;                    :kondo "^::permission on keyed is not the id of a concern: permission here is the concern app.perms/permission, whose id is :app.perms/permission. Write ^:app.perms/permission or ^{:concerns #{permission}}"}
;;                  {:at [38 4] :level :warning :names "^::permission on keyed names no concern of extra.e70-referred-keyword-cljc, whos"
;;                    :kondo "^::permission on keyed names no concern of extra.e70-referred-keyword-cljc, whose concerns are audit: the macros ignore the key, so keyed carries no concern for it"}
;;                  {:at [39 6] :level :error :names "^::permission on unkeyed is not the id of a concern"
;;                    :kondo "^::permission on unkeyed is not the id of a concern: permission here is the concern app.perms/permission, whose id is :app.perms/permission. Write ^:app.perms/permission or ^{:concerns #{permission}}"}
;;                  {:at [39 6] :level :warning :names "^::permission on unkeyed names no concern of extra.e70-referred-keyword-cljc, wh"
;;                    :kondo "^::permission on unkeyed names no concern of extra.e70-referred-keyword-cljc, whose concerns are audit: the macros ignore the key, so unkeyed carries no concern for it"}]
;;         :cold [{:at [34 15] :level :error :names "::permission in the :concerns of moves is not the id of a concern"
;;                  :kondo "::permission in the :concerns of moves is not the id of a concern: permission here is app.perms/permission, a var of another namespace, and a concern's keyword is its own id. Where app.perms/permission is a concern, write permission or :app.perms/permission"}
;;                {:at [35 25] :level :error :names "::permission in the :concerns of counted is not the id of a concern"
;;                  :kondo "::permission in the :concerns of counted is not the id of a concern: permission here is app.perms/permission, a var of another namespace, and a concern's keyword is its own id. Where app.perms/permission is a concern, write permission or :app.perms/permission"}
;;                {:at [36 16] :level :error :names "::cast-into-box in the :concerns of casts is not the id of a concern"
;;                  :kondo "::cast-into-box in the :concerns of casts is not the id of a concern: cast-into-box here is app.perms/cast-into-box, a var of another namespace, and a concern's keyword is its own id. Where app.perms/cast-into-box is a concern, write cast-into-box or :app.perms/cast-into-box"}
;;                {:at [37 17] :level :error :names "::count in the :concerns of counts names no concern that rec/defconcern defines"
;;                  :kondo "::count in the :concerns of counts names no concern that rec/defconcern defines: a keyword there is a concern's id"}
;;                {:at [38 4] :level :warning :names "^::permission on keyed names no concern of extra.e70-referred-keyword-cljc, whos"
;;                  :kondo "^::permission on keyed names no concern of extra.e70-referred-keyword-cljc, whose concerns are audit: the macros ignore the key, so keyed carries no concern for it"}
;;                {:at [39 6] :level :warning :names "^::permission on unkeyed names no concern of extra.e70-referred-keyword-cljc, wh"
;;                  :kondo "^::permission on unkeyed names no concern of extra.e70-referred-keyword-cljc, whose concerns are audit: the macros ignore the key, so unkeyed carries no concern for it"}]}
(ns extra.e70-referred-keyword-cljc (:require [recognitum.core :as rec] [app.perms :as perms :refer [permission cast-into-box]]))
(rec/defconcern audit "Checks an auditor reads.")
(rec/defproven-in Ballot [voter]
  rec/checks
  ^{:concerns ::permission} (moves [] (some? voter))
  ^{:concerns #{::audit ::permission}} (counted [] (some? voter))
  ^{:concerns [::cast-into-box]} (casts [] (some? voter))
  ^{:concerns #{::count}} (counts [] (some? voter))
  ^::permission (keyed [] (some? voter))
  (^{::permission false} unkeyed [] (some? voter))
  ^{:concerns #{permission :app.perms/permission ::audit audit}} (fine [] (some? voter))
  ^::perms/permission (fine-key [] (some? voter)))
