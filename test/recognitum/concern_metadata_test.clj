(ns recognitum.concern-metadata-test
  "A check's concerns and `:override` are metadata on its clause or on its name: `:concerns`,
  `:override`, and a concern's id as a key. Written anywhere else they are refused, since a
  dropped concern would leave its check out of every selection by it, and a seal by it would
  pass without running the check. Every other metadata key is ignored."
  (:require
   [clojure.test :refer [deftest is testing]]
   [recognitum.core :as rec]))

(rec/defconcern permission "Checks on the acting user's rights.")
(rec/defconcern audit "Checks an auditor reads.")

(rec/defchecks positives [x]
  rec/checks
  (x-positive [] (pos? x)))

(defprotocol Labelled (label [x]))

(defn- refusal [form]
  (try (binding [*ns* (the-ns 'recognitum.concern-metadata-test)] (eval form)) nil
       (catch clojure.lang.Compiler$CompilerException e (:message (ex-data (ex-cause e))))))

(defn- make [form tname]
  (binding [*ns* (the-ns 'recognitum.concern-metadata-test)]
    (eval form)
    (eval (list 'fn '[m] (list (symbol (str "map->" tname)) 'm)))))

(defn- carried
  "The ids of the checks of the type that `form` defines, named `tname`, that each concern of
  `concerns` selects."
  [form tname & concerns]
  (let [c (class ((make form tname) {::a 1}))]
    (mapv #(rec/checks-of % c) concerns)))

(defn- in-scratch
  "Evaluates each of `texts` in a new namespace that refers `permission` and `x-positive` from
  this one, aliases this one as `cm` and recognitum.core as `rec`: for each, nil where it loads,
  or the message of its refusal."
  [& texts]
  (let [scratch 'recognitum.concern-metadata-test.scratch
        n (create-ns scratch)]
    (try
      (binding [*ns* n]
        (refer-clojure)
        (alias 'rec 'recognitum.core)
        (alias 'cm 'recognitum.concern-metadata-test)
        (refer 'recognitum.concern-metadata-test :only '[permission x-positive]))
      (mapv (fn [text]
              (try (binding [*ns* n] (load-string text)) nil
                   (catch clojure.lang.Compiler$CompilerException e (:message (ex-data (ex-cause e))))))
            texts)
      (finally (remove-ns scratch)))))

;;; ------------------------------------------------------------------ what is read

(deftest concerns-on-the-clause-or-its-name-are-carried
  (testing "a set, a vector, a list or one concern alone, by symbol or by id"
    (doseq [[tname clause] [['S '^{:concerns #{permission ::audit}} (never [] (= a :never))]
                            ['V '^{:concerns [permission audit]} (never [] (= a :never))]
                            ['L '^{:concerns (::permission audit)} (never [] (= a :never))]
                            ['N '(^{:concerns #{permission audit}} never [] (= a :never))]]]
      (testing (pr-str (meta clause))
        (is (= [#{::never} #{::never}]
               (carried (list 'rec/defproven-in tname '[a] 'rec/checks clause) tname ::permission ::audit))))))
  (testing "one concern alone"
    (is (= [#{::never} #{}]
           (carried '(rec/defproven-in One [a] rec/checks ^{:concerns permission} (never [] (= a :never)))
                    'One ::permission ::audit))))
  (testing "a concern written twice, in one spelling or two, is carried once"
    (is (= [#{::never}]
           (carried '(rec/defproven-in Twice [a] rec/checks
                                       ^{:concerns [permission ::permission permission]} (never [] (= a :never)))
                    'Twice ::permission))))
  (testing "qualified by an alias of the concern's namespace"
    (is (= [nil] (in-scratch "(rec/defproven K [a] rec/checks ^{:concerns #{cm/permission}} (c [] (pos? a)))"))))
  (testing "on a bundle's check"
    (is (nil? (refusal '(rec/defchecks meta-checks [a] rec/checks
                          ^{:concerns #{permission}} (snever [] "never" (= a :never))))))
    (is (= #{::permission} (:concerns @(resolve 'recognitum.concern-metadata-test/snever))))
    (is (= "never" (:doc (meta (resolve 'recognitum.concern-metadata-test/snever))))))
  (testing "an empty collection, or nil, gives no concern"
    (is (= [#{}] (carried '(rec/defproven-in Empty [a] rec/checks ^{:concerns #{}} (never [] (= a :never)))
                          'Empty ::permission)))))

(deftest a-concern-s-id-as-a-key-is-that-concern
  (testing "on the clause, on its name, two stacked, and beside :concerns"
    (is (= [#{::c1 ::c2 ::c3 ::c4} #{::c3 ::c4}]
           (carried '(rec/defproven-in Keys2 [a] rec/checks
                                       ^::permission (c1 [] (pos? a))
                                       (^::permission c2 [] (pos? a))
                                       ^::permission ^::audit (c3 [] (pos? a))
                                       ^::audit ^{:concerns #{permission}} (c4 [] (pos? a)))
                    'Keys2 ::permission ::audit))))
  (testing "a truthy value gives the concern; false and nil give none"
    (is (= [#{::yes ::any} #{}]
           (carried '(rec/defproven-in Values [a] rec/checks
                                       ^{::permission :anything} (any [] (pos? a))
                                       ^{::permission true} (yes [] (pos? a))
                                       ^{::permission false} (no [] (pos? a))
                                       ^{::permission nil ::audit false} (none [] (pos? a)))
                    'Values ::permission ::audit))))
  (testing "the full keyword, and a keyword through an alias of the concern's namespace"
    (is (= [nil nil]
           (in-scratch "(rec/defproven K [a] rec/checks ^:recognitum.concern-metadata-test/permission (c [] (pos? a)))"
                       "(rec/defproven K2 [a] rec/checks ^::cm/audit (c [] (pos? a)))"))))
  (testing ":override and a concern's key, on one clause"
    (let [v ((make '(rec/defproven-in O [a] positives (x [] a)
                                      rec/checks ^:override ^::audit (recognitum.concern-metadata-test/x-positive [] (pos? a)))
                   'O)
             {::a -1})]
      (is (= #{::x-positive} (rec/checks-of ::audit (class v))))
      (is (false? (rec/proves? v ::audit))))))

(deftest what-writes-no-concern-may-sit-apart-from-the-concerns
  (is (= [#{::x-positive}]
         (carried '(rec/defproven-in Split [a] positives (x [] a) rec/checks
                                     ^{:concerns #{audit}} (^:override recognitum.concern-metadata-test/x-positive [] (pos? a)))
                  'Split ::audit))
      "an override on the name and its concerns on the clause")
  (is (= [#{::x-positive}]
         (carried '(rec/defproven-in Split2 [a] positives (x [] a) rec/checks
                                     ^:override (^::audit recognitum.concern-metadata-test/x-positive [] (pos? a)))
                  'Split2 ::audit))
      "an override on the clause and a concern's key on the name")
  (is (= [#{::spelt} #{::other}]
         (carried '(rec/defproven-in Apart [a] rec/checks
                                     ^::audt (^::audit spelt [] (pos? a))
                                     ^{:user/note "n"} (^{:concerns #{permission}} other [] (pos? a)))
                  'Apart ::audit ::permission))
      "a key that names no concern, and a key of another namespace, beside a concern"))

(deftest other-metadata-is-ignored
  (testing "on a clause, its name, its waits, a section's head, a binding's head and an input clause"
    (is (= [#{::never}]
           (carried '(rec/defproven-in Other [a] ^{:user/note "b"} positives ^:private (^String x [] a)
                                       ^{:user/note "h"} rec/checks
                                       ^{:user/note "c" :concerns #{permission}} (^String never ^:user/w [] (= a :never)))
                    'Other ::permission))))
  (testing "a concern's keys on a protocol's head, which is no checks section"
    (is (nil? (refusal '(rec/defproven Labels [a] rec/checks (ok [] true)
                                       ^{:concerns #{permission}} ^::audit Labelled (label [this] "t"))))))
  (testing "::name of a referred concern where the keys are not read: a key like any other"
    (is (= [nil nil]
           (in-scratch "(rec/defproven K [a] rec/checks (c ^::permission [] (pos? a)))"
                       "(rec/defproven K2 [a] ^::permission rec/checks (c [] (pos? a)))"))))
  (testing "a qualified key that names no concern, such as a misspelt one"
    (is (= [#{}]
           (carried '(rec/defproven-in Misspelt [a] rec/checks ^::permision (never [] (= a :never)))
                    'Misspelt ::permission)))))

(deftest a-referred-concern-named-by-its-symbol-is-carried-under-its-own-id
  (let [scratch 'recognitum.concern-metadata-test.referring
        n (create-ns scratch)]
    (try
      (binding [*ns* n]
        (refer-clojure)
        (alias 'rec 'recognitum.core)
        (refer 'recognitum.concern-metadata-test :only '[permission])
        (load-string "(rec/defproven-in Referring [a] rec/checks
                        ^{:concerns #{permission}} (positive [] (pos? a))
                        (unselected [] true))"))
      (let [mk (resolve (symbol (str scratch) "map->Referring"))
            c (class (mk {(keyword (str scratch) "a") 1}))
            ok (mk {(keyword (str scratch) "a") 1})
            id (keyword (str scratch) "positive")
            bad (mk {(keyword (str scratch) "a") -1})]
        (testing "the check carries the concern under the concern's own id, not the referring namespace's"
          (is (= #{id} (rec/checks-of ::permission c)))
          (is (= :recognitum/unknown-name
                 (try (rec/checks-of (keyword (str scratch) "permission") c) nil
                      (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))
              "the referring namespace has no concern of that id"))
        (testing "a value on which the check fails is not proved by the concern"
          (is (false? (rec/proves? bad permission)))
          (is (false? (rec/proves? bad ::permission)))
          (is (= #{id} (try (rec/seal bad permission) nil
                            (catch clojure.lang.ExceptionInfo e
                              (when (= :recognitum/check-failed (:error (ex-data e)))
                                (set (keys (:failed (ex-data e))))))))
              "a seal by the concern refuses, naming the check"))
        (testing "a value on which the check passes is sealed and proved by the concern"
          (is (some? (rec/seal ok permission)))
          (is (true? (rec/proves? ok permission)))))
      (finally (remove-ns scratch)))))

;;; ------------------------------------------------------------------ what is refused

(deftest a-key-written-on-both-the-clause-and-its-name-is-refused
  (is (= ":concerns is written on both the clause never and its name: write it in one place"
         (refusal '(rec/defproven T [a] rec/checks
                                  ^{:concerns #{audit}} (^{:concerns #{permission}} never [] (= a :never))))))
  (is (= ":override is written on both the clause recognitum.concern-metadata-test/x-positive and its name: write it in one place"
         (refusal '(rec/defproven T [a] positives (x [] a)
                                  rec/checks ^:override (^:override recognitum.concern-metadata-test/x-positive [] true)))))
  (is (= "::permission is written on both the clause never and its name: write it in one place"
         (refusal '(rec/defchecks b [a] rec/checks ^::permission (^::permission never [] (= a :never))))))
  (testing "whatever the two values"
    (is (= "::audit is written on both the clause never and its name: write it in one place"
           (refusal '(rec/defproven T [a] rec/checks ^{::audit false} (^::audit never [] (= a :never)))))))
  (testing "::name of a referred concern on both is refused as no concern's id"
    (is (= [(str "^::permission on c is not the id of a concern: permission here is the concern"
                 " recognitum.concern-metadata-test/permission, whose id is"
                 " :recognitum.concern-metadata-test/permission. Write"
                 " ^:recognitum.concern-metadata-test/permission or ^{:concerns #{permission}}")]
           (in-scratch "(rec/defproven K [a] rec/checks ^::permission (^::permission c [] (pos? a)))")))))

(deftest a-concern-written-on-both-the-clause-and-its-name-is-refused
  (testing "a concern's key on the clause and :concerns on the name"
    (is (= (str "the concerns of never are written on both the clause, as ^::audit, and its name,"
                " as ^{:concerns #{permission}}: write them in one place")
           (refusal '(rec/defproven T [a] rec/checks ^::audit (^{:concerns #{permission}} never [] (= a :never)))))))
  (testing ":concerns on the clause and a concern's key on the name"
    (is (= (str "the concerns of never are written on both the clause, as ^{:concerns #{permission}}, and its"
                " name, as ^::audit: write them in one place")
           (refusal '(rec/defproven T [a] rec/checks ^{:concerns #{permission}} (^::audit never [] (= a :never)))))))
  (testing "two concerns' keys, one in each place, on a bundle's check"
    (is (= (str "the concerns of never are written on both the clause, as ^::permission, and its name,"
                " as ^::audit: write them in one place")
           (refusal '(rec/defchecks b [a] rec/checks ^::permission (^::audit never [] (= a :never)))))))
  (testing "whatever the values"
    (is (= (str "the concerns of never are written on both the clause, as ^{::permission false}, and its"
                " name, as ^::audit: write them in one place")
           (refusal '(rec/defproven T [a] rec/checks ^{::permission false} (^::audit never [] (= a :never)))))))
  (testing "one concern, under a different key in each place"
    (is (= (str "the concerns of never are written on both the clause, as ^::audit, and its name,"
                " as ^{:concerns #{audit}}: write them in one place")
           (refusal '(rec/defproven T [a] rec/checks ^::audit (^{:concerns #{audit}} never [] (= a :never)))))))
  (testing "::name of a referred concern writes no concern, and is refused as no concern's id"
    (is (= [(str "^::permission on c is not the id of a concern: permission here is the concern"
                 " recognitum.concern-metadata-test/permission, whose id is"
                 " :recognitum.concern-metadata-test/permission. Write"
                 " ^:recognitum.concern-metadata-test/permission or ^{:concerns #{permission}}")]
           (in-scratch "(rec/defproven K [a] rec/checks ^::permission (^::cm/audit c [] (pos? a)))")))))

(deftest a-map-of-concerns-is-refused
  (is (= (str "^{:concerns {permission true}} on the clause never: the value of :concerns is a concern or a"
              " collection of concerns other than a map, as in ^{:concerns #{permission}}")
         (refusal '(rec/defproven T [a] rec/checks ^{:concerns {permission true}} (never [] (= a :never))))))
  (is (= (str "^{:concerns {:a 1, \"b\" 2}} on the name of never: the value of :concerns is a concern or a"
              " collection of concerns other than a map")
         (refusal '(rec/defchecks b [a] rec/checks (^{:concerns {:a 1 "b" 2}} never [] (= a :never)))))))

(deftest a-concern-that-names-nothing-is-refused
  (testing "a symbol: a name that resolves to nothing, a var that is no concern, a field"
    (doseq [s '[permision x-positive a refusal]]
      (is (= (str s " in the :concerns of never is not a concern: a symbol there names a var that"
                  " rec/defconcern defines")
             (refusal (list 'rec/defproven 'T '[a] 'rec/checks
                            (with-meta '(never [] (= a :never)) {:concerns #{'permission s}})))))))
  (testing "a keyword that is no concern's id"
    (is (= (str "::nope in the :concerns of never names no concern that rec/defconcern defines: a keyword"
                " there is a concern's id")
           (refusal '(rec/defchecks b [a] rec/checks ^{:concerns ::nope} (never [] true)))))
    (is (= (str ":permission in the :concerns of never names no concern that rec/defconcern defines: a"
                " keyword there is a concern's id")
           (refusal '(rec/defchecks b [a] rec/checks (^{:concerns [:permission]} never [] true))))))
  (testing "neither a symbol nor a keyword"
    (is (= "\"x\" in the :concerns of never is not a concern: a concern is written as its symbol or its id"
           (refusal '(rec/defchecks b [a] rec/checks ^{:concerns #{"x"}} (never [] true)))))))

(deftest a-clause-of-another-shape-is-refused
  (let [shape (fn [clause] (str "a clause is (name [waits] \"doc\"? body): " (pr-str clause)))]
    (testing "waits that are not a vector"
      (doseq [waits [nil #{} () {}]
              :let [clause (list 'never waits '(= a :never))]]
        (is (= (shape clause) (refusal (list 'rec/defproven 'T '[a] 'rec/checks clause))) (pr-str clause))
        (is (= (shape clause) (refusal (list 'rec/defchecks 'b '[a] 'rec/checks clause))) (pr-str clause))))
    (testing "a name that is not a symbol"
      (is (= (shape '("never" [] true)) (refusal '(rec/defproven T [a] rec/checks ("never" [] true))))))
    (testing "a vector in a bundle's checks"
      (is (= (shape '[never [] true]) (refusal '(rec/defchecks b [a] rec/checks [never [] true])))))
    (testing "an input clause"
      (is (= (shape '(x nil a)) (refusal '(rec/defproven T [a] positives (x nil a))))))))

(deftest a-keyword-of-another-namespace-is-shown-by-the-first-alias-of-its-namespace
  (let [scratch 'recognitum.concern-metadata-test.aliased
        n (create-ns scratch)
        said (fn [text] (try (binding [*ns* n] (load-string text)) nil
                             (catch clojure.lang.Compiler$CompilerException e (:message (ex-data (ex-cause e))))))
        nope (fn [shown] (str shown " in the :concerns of never names no concern that rec/defconcern defines:"
                              " a keyword there is a concern's id"))
        text "(rec/defchecks b [a] rec/checks ^{:concerns :recognitum.concern-metadata-test/nope} (never [] true))"]
    (try
      (binding [*ns* n]
        (refer-clojure)
        (alias 'rec 'recognitum.core)
        (alias 'cm 'recognitum.concern-metadata-test))
      (is (= (nope "::cm/nope") (said text)))
      (binding [*ns* n] (alias 'c2 'recognitum.concern-metadata-test))
      (is (= (nope "::c2/nope") (said text)) "the first alias in the order of their names")
      (is (= (nope ":no.such/nope")
             (said "(rec/defchecks b [a] rec/checks ^{:concerns :no.such/nope} (never [] true))"))
          "a namespace with no alias, in full")
      (finally (remove-ns scratch)))))

(deftest a-concern-written-as-a-keyword-is-its-own-id
  (let [not-the-id (fn [shown where right]
                     (str shown " is not the id of a concern: permission " where " is the concern"
                          " recognitum.concern-metadata-test/permission, whose id is"
                          " :recognitum.concern-metadata-test/permission. Write " right))]
    (testing "::name of a referred concern, in :concerns or as a key, in a type or a bundle"
      (is (= [(not-the-id "::permission in the :concerns of c" "here"
                          "permission or :recognitum.concern-metadata-test/permission")
              (not-the-id "::permission in the :concerns of c" "here"
                          "permission or :recognitum.concern-metadata-test/permission")
              (not-the-id "^::permission on c" "here"
                          "^:recognitum.concern-metadata-test/permission or ^{:concerns #{permission}}")
              (not-the-id "^::permission on c" "here"
                          "^:recognitum.concern-metadata-test/permission or ^{:concerns #{permission}}")]
             (in-scratch "(rec/defproven K [a] rec/checks ^{:concerns #{::permission ::cm/audit}} (c [] (pos? a)))"
                         "(rec/defchecks bk [a] rec/checks (^{:concerns ::permission} c [] (pos? a)))"
                         "(rec/defproven K [a] rec/checks ^::permission (c [] (pos? a)))"
                         "(rec/defchecks bk [a] rec/checks (^{::permission false} c [] (pos? a)))"))))
    (testing "the keyword of another namespace that refers the concern"
      (let [scratch 'recognitum.concern-metadata-test.referring]
        (try
          (binding [*ns* (create-ns scratch)]
            (refer-clojure)
            (refer 'recognitum.concern-metadata-test :only '[permission]))
          (is (= (not-the-id ":recognitum.concern-metadata-test.referring/permission in the :concerns of c"
                             "in recognitum.concern-metadata-test.referring"
                             "permission or :recognitum.concern-metadata-test/permission")
                 (refusal '(rec/defproven K [a] rec/checks
                                          ^{:concerns #{:recognitum.concern-metadata-test.referring/permission}} (c [] (pos? a))))))
          (finally (remove-ns scratch)))))
    (testing "::name of a referred var that is no concern"
      (is (= [(str "::x-positive in the :concerns of c names no concern that rec/defconcern defines: a"
                   " keyword there is a concern's id")
              nil]
             (in-scratch "(rec/defproven K [a] rec/checks ^{:concerns ::x-positive} (c [] (pos? a)))"
                         "(rec/defproven K2 [a] rec/checks ^::x-positive (c [] (pos? a)))"))))
    (testing "the right spellings are accepted"
      (is (= [nil nil]
             (in-scratch (str "(rec/defproven K [a] rec/checks ^{:concerns #{permission ::cm/permission"
                              " :recognitum.concern-metadata-test/audit}} (c [] (pos? a)))")
                         "(rec/defproven K2 [a] rec/checks ^:recognitum.concern-metadata-test/permission (c [] (pos? a)))"))))))

(deftest concerns-where-they-are-not-read-are-refused
  (let [remedy (fn [shown nm] (str ": a check's concerns and :override are read on its clause or on its name, as in "
                                   shown " (" nm " [waits] body)"))]
    (testing "on a clause's waits"
      (is (= (str "^::permission on the waits of never" (remedy "^::permission" "never"))
             (refusal '(rec/defproven T [a] rec/checks (never ^::permission [] (= a :never))))))
      (is (= (str "^{:concerns #{audit}} on the waits of never" (remedy "^{:concerns #{audit}}" "never"))
             (refusal '(rec/defproven-in T [a] rec/checks (never ^{:concerns #{audit}} [] (= a :never))))))
      (is (= (str "^:override on the waits of never" (remedy "^:override" "never"))
             (refusal '(rec/defchecks b [a] rec/checks (never ^:override [] (= a :never)))))))
    (testing "on a section's head"
      (is (= (str "^::permission on rec/checks" (remedy "^::permission" "name"))
             (refusal '(rec/defproven T [a] ^::permission rec/checks (never [] (= a :never))))))
      (is (= (str "^:override on rec/checks" (remedy "^:override" "name"))
             (refusal '(rec/defchecks b [a] ^:override rec/checks (never [] (= a :never))))))
      (is (= (str "^{:concerns #{permission}} on the binding of positives" (remedy "^{:concerns #{permission}}" "name"))
             (refusal '(rec/defproven T [a] ^{:concerns #{permission}} positives (x [] a) rec/checks (ok [] true))))))
    (testing "the value is not judged there: a concern that names nothing is refused as misplaced"
      (is (= (str "^{:concerns nope} on the waits of never" (remedy "^{:concerns nope}" "never"))
             (refusal '(rec/defproven T [a] rec/checks (never ^{:concerns nope} [] (= a :never))))))))
  (testing "on an input clause, its name or its waits"
    (let [input-remedy ": an input clause takes no concern and no :override"]
      (is (= (str "^::permission on input clause x of positives" input-remedy)
             (refusal '(rec/defproven T [a] positives ^::permission (x [] a) rec/checks (ok [] true)))))
      (is (= (str "^:override on input clause x of positives" input-remedy)
             (refusal '(rec/defproven T [a] positives ^:override (x [] a) rec/checks (ok [] true)))))
      (is (= (str "^{:concerns #{permission}} on the name of input clause x of positives" input-remedy)
             (refusal '(rec/defproven T [a] positives (^{:concerns #{permission}} x [] a) rec/checks (ok [] true)))))
      (is (= (str "^::audit on the waits of input clause x of positives" input-remedy)
             (refusal '(rec/defproven T [a] positives (x ^::audit [] a) rec/checks (ok [] true))))))))

(defn- failed [v] (set (keys (:failed (rec/check v rec/every)))))

(deftest the-concerns-written-right-after-the-waits-are-body-forms
  (testing "a concern's symbol or id, or a set of them, there gives the check no concern"
    (let [v ((make '(rec/defproven-in Old [a] rec/checks
                                      (never [] permission (= a :never))
                                      (kept [] #{::audit permission} "Doc." (pos? a)))
                   'Old)
             {::a 1})]
      (is (= #{} (rec/checks-of ::permission (class v)) (rec/checks-of ::audit (class v))))
      (is (= #{::never} (failed v)) "the body's last form decides, as in any check")))
  (testing ":override there makes no override, so a clause named by a bundle's check is refused"
    (is (= (str "recognitum.concern-metadata-test/x-positive is qualified: write ^:override on the clause"
                " to replace that bundle check")
           (refusal '(rec/defproven T [a] positives (x [] a)
                                    rec/checks (recognitum.concern-metadata-test/x-positive [] :override true)))))))

;;; ------------------------------------------------------------------ the body

(deftest every-other-form-before-the-last-is-a-body-form
  (testing "a keyword that is no concern's id, a vector or a map of concerns, a field, a literal"
    (let [v ((make '(rec/defproven-in Lead [a] rec/checks
                                      (kw [] ::q (pos? a))
                                      (unknown [] :permission (pos? a))
                                      (vec [] [permission audit] (pos? a))
                                      (mp [] {:concerns #{permission}} (pos? a))
                                      (field [] a (pos? a))
                                      (lit [] 1 (pos? a)))
                   'Lead)
             {::a 1})]
      (is (= #{} (failed v)))
      (is (= #{} (rec/checks-of ::permission (class v)) (rec/checks-of ::audit (class v))))))
  (testing "a concern after the docstring or after another form gives the check no concern"
    (let [mk (make '(rec/defproven-in Late [a] rec/checks
                                      (after-doc [] "The actor may." permission (pos? a))
                                      (after-form [] (pos? a) #{audit} (pos? a)))
                   'Late)
          v (mk {::a -1})]
      (is (= #{} (rec/checks-of permission (class v)) (rec/checks-of audit (class v))))
      (is (= #{::after-doc ::after-form} (failed v)))
      (testing "and no check carries the concern, so a seal by it is refused and proves? by it is false"
        (is (= :recognitum/selects-nothing
               (try (rec/seal v permission) nil
                    (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))
        (is (false? (rec/proves? v permission))))))
  (testing "a concern as the last of several forms"
    (doseq [clause '[(alone [] (pos? a) permission)
                     (alone [] "Doc." (pos? a) ::permission)]]
      (is (nil? (refusal (list 'rec/defproven-in 'Last '[a] 'rec/checks clause))) (pr-str clause)))))

(deftest a-check-whose-whole-body-is-a-concern-carries-none-and-fails
  (doseq [clause '[(allowed [] permission)
                   (allowed [] "The actor may." ::permission)
                   (allowed [] #{permission 1})
                   (allowed [] ::q)]]
    (testing (pr-str clause)
      (let [v ((make (list 'rec/defproven-in 'Whole '[a] 'rec/checks '(ok [] (pos? a)) clause) 'Whole) {::a 1})]
        (is (= #{::allowed} (failed v)) "the body's value is not true")
        (is (= #{} (rec/checks-of ::permission (class v)))))))
  (testing "::name of a referred concern as the whole body"
    (is (= [nil] (in-scratch "(rec/defproven K [a] rec/checks (c [] ::permission))"))))
  (testing "an input clause's one form is the input's value"
    (is (nil? (refusal '(rec/defproven T [a] positives (x [] permission) rec/checks (ok [] true)))))))

(def ^:private statements (atom 0))

(deftest a-body-of-several-forms-runs-each-and-answers-the-last
  (let [mk (make '(rec/defproven-in Several [a] rec/checks
                                    (counted [] (swap! statements inc) (pos? a)))
                 'Several)]
    (reset! statements 0)
    (is (= #{} (failed (mk {::a 1}))) "the last form's true passes the check")
    (is (= 1 @statements) "the first form ran")
    (is (= #{::counted} (failed (mk {::a -1}))) "the last form's false fails the check")
    (is (= 2 @statements))))

;;; ------------------------------------------------------------------ names

(deftest a-concern-and-a-check-or-field-do-not-share-a-name
  (let [clash (fn [what n] (str "the " what " " n " of T has the id of a concern, :recognitum.concern-metadata-test/"
                                n ": a concern, a check and a field of one namespace do not share a name. Rename the "
                                what " or the concern"))]
    (testing "a type's field, own check, or bound bundle check"
      (is (= (clash "field" "audit") (refusal '(rec/defproven T [audit] rec/checks (ok [] true)))))
      (is (= (clash "field" "audit") (refusal '(rec/defproven T [audit permission] rec/checks (ok [] true))))
          "the first of the fields, in order")
      (is (= (clash "check" "permission") (refusal '(rec/defproven T [a] rec/checks (permission [] (pos? a))))))
      (is (= [nil nil (str "the check clashing of K has the id of a concern, :recognitum.concern-metadata-test.scratch/clashing:"
                           " a concern, a"
                           " check and a field of one namespace do not share a name. Rename the check or the concern")]
             (in-scratch "(rec/defchecks bundled [u] rec/checks (clashing [] (pos? u)))"
                         "(rec/defconcern clashing \"Defined after the bundle, so its var is the concern's.\")"
                         "(rec/defproven K [a] bundled (u [] a) rec/checks (ok [] true))")))))
  (testing "a concern of another namespace, referred, collides with nothing"
    (is (= [nil] (in-scratch "(rec/defproven K [a] rec/checks (permission [] (pos? a)))"))))
  (testing "a concern defined after a type that has its name"
    (let [clash (fn [what n] (str n " is the name of a " what " of recognitum.concern-metadata-test/Named,"
                                  " :recognitum.concern-metadata-test/" n ": a concern, a check and a field of one"
                                  " namespace do not share a name. Rename the concern or the " what))]
      (is (nil? (refusal '(rec/defproven Named [later-field] rec/checks (later-check [] true)))))
      (is (nil? (refusal '(rec/defproven Shared [later-field] rec/checks (ok [] true))))
          "a second type with the field: the refusal names the first type, in the order of their names")
      (is (= (clash "field" "later-field") (refusal '(rec/defconcern later-field "A field's name."))))
      (is (= (clash "check" "later-check") (refusal '(rec/defconcern later-check "A check's name."))))
      (is (nil? (refusal '(rec/defconcern later-other "No type's name.")))))))

(deftest the-corpus-s-concern-keys-on-a-clause-and-its-name-give-the-check-the-concern
  (doseq [[file nsym] [["test/corpus/extra/e53_metadata_on_clause_name.clj" 'extra.e53-metadata-on-clause-name]
                       ["test/corpus/extra/e58_metadata_on_clause.clj" 'extra.e58-metadata-on-clause]]]
    (testing file
      (load-file file)
      (let [c (ns-resolve nsym 'Ballot)]
        (is (= #{(keyword (str nsym) "never")} (rec/checks-of (keyword (str nsym) "permission") c)))))))

(deftest a-bundle-check-s-var-keeps-none-of-the-metadata-on-its-name
  (is (nil? (refusal '(rec/defchecks named-checks [a] rec/checks
                        (^{:concerns (permission) :user/note "n"} listed [] (pos? a))))))
  (let [m (meta (resolve 'recognitum.concern-metadata-test/listed))]
    (is (not (contains? m :concerns)))
    (is (not (contains? m :user/note)))
    (is (= #{::permission} (:concerns @(resolve 'recognitum.concern-metadata-test/listed))))))
