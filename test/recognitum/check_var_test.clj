(ns recognitum.check-var-test
  "A bundle's check defines a var under its name, and replaces a var the namespace already has
  under that name: `rec/defchecks` refuses nothing for it, and prints a warning where Clojure
  prints none."
  (:require
   [clojure.test :refer [deftest is testing]]
   [recognitum.core]))

(defn- loaded
  "Loads `text` in a new namespace that aliases `recognitum.core` as `rec`, and calls `f` with
  the namespace's name and what the load printed to `*err*`. The lines of `text` are numbered
  from 1. Removes the namespace after."
  [text f]
  (let [nsym (symbol (str "recognitum.check-var-test.n" (System/nanoTime)))
        err (java.io.StringWriter.)]
    (try
      (binding [*err* err]
        (load-string (str "(ns " nsym " (:require [recognitum.core :as rec]))\n" text)))
      (f nsym (str err))
      (finally (remove-ns nsym)))))

(defn- value [nsym s] @(ns-resolve nsym s))

(defn- check-of-bundle?
  "Whether the var `s` of `nsym` holds the check `s` of the bundle `bundle` of `nsym`."
  [nsym s bundle]
  (let [v (value nsym s)]
    (and (= :check (:recognitum/kind v)) (= s (:name v)) (= (symbol (str nsym) (str bundle)) (:bundle v)))))

(def ^:private helper-then-check
  (str "(defn sized [xs] (count xs))\n"
       "(rec/defchecks small [xs]\n"
       "  rec/checks\n"
       "  (sized [] (< (count xs) 3)))\n"))

(deftest a-check-that-replaces-a-helper-warns-and-is-defined
  (loaded helper-then-check
          (fn [nsym err]
            (is (= (str "WARNING: " nsym "/small, check sized, line 5: the check's var replaces #'" nsym "/sized\n")
                   err))
            (is (check-of-bundle? nsym 'sized 'small))
            (is (= :bundle (:recognitum/kind (value nsym 'small)))))))

(deftest the-same-form-evaluated-again-warns-of-nothing
  (loaded (str helper-then-check
               "(rec/defchecks small [xs]\n"
               "  rec/checks\n"
               "  (sized [] (< (count xs) 3)))\n")
          (fn [nsym err]
            (is (= 1 (count (re-seq #"WARNING" err))) err)
            (is (check-of-bundle? nsym 'sized 'small)))))

(deftest a-check-named-like-its-bundle-warns-each-time-and-replaces-the-bundle
  (let [form (str "(rec/defchecks sized [xs]\n"
                  "  rec/checks\n"
                  "  (sized [] (< (count xs) 3)))\n")]
    (loaded (str form form)
            (fn [nsym err]
              (let [line (fn [n] (str "WARNING: " nsym "/sized, check sized, line " n
                                      ": the check's var replaces the bundle's own var #'" nsym "/sized\n"))]
                (is (= (str (line 4) (line 7)) err)))
              (is (check-of-bundle? nsym 'sized 'sized) "the var holds the check, not the bundle")))))

(deftest a-check-named-like-another-bundle-s-check-warns-and-is-defined
  (loaded (str "(rec/defchecks few [xs]\n"
               "  rec/checks\n"
               "  (small [] (< (count xs) 3)))\n"
               "(rec/defchecks tiny [xs]\n"
               "  rec/checks\n"
               "  (small [] (< (count xs) 2)))\n")
          (fn [nsym err]
            (is (= (str "WARNING: " nsym "/tiny, check small, line 7: the check's var replaces #'" nsym "/small\n")
                   err))
            (is (check-of-bundle? nsym 'small 'tiny)))))

(deftest a-check-named-like-another-bundle-warns-and-is-defined
  (loaded (str "(rec/defchecks few [xs]\n"
               "  rec/checks\n"
               "  (small [] (< (count xs) 3)))\n"
               "(rec/defchecks tiny [xs]\n"
               "  rec/checks\n"
               "  (few [] (< (count xs) 2)))\n")
          (fn [nsym err]
            (is (= (str "WARNING: " nsym "/tiny, check few, line 7: the check's var replaces #'" nsym "/few\n")
                   err))
            (is (check-of-bundle? nsym 'few 'tiny)))))

(deftest a-check-named-like-a-referred-var-gets-clojure-s-warning-alone
  (testing "a var referred from another namespace"
    (loaded (str "(require '[clojure.string :refer [join]])\n"
                 "(rec/defchecks joined [xs]\n"
                 "  rec/checks\n"
                 "  (join [] (some? xs)))\n")
            (fn [nsym err]
              (is (= (str "WARNING: join already refers to: #'clojure.string/join in namespace: " nsym
                          ", being replaced by: #'" nsym "/join\n")
                     err))
              (is (check-of-bundle? nsym 'join 'joined)))))
  (testing "a var of clojure.core"
    (loaded (str "(rec/defchecks counted [xs]\n"
                 "  rec/checks\n"
                 "  (count [] (some? xs)))\n")
            (fn [nsym err]
              (is (= (str "WARNING: count already refers to: #'clojure.core/count in namespace: " nsym
                          ", being replaced by: #'" nsym "/count\n")
                     err))
              (is (check-of-bundle? nsym 'count 'counted))))))

(deftest a-bundle-whose-names-are-free-warns-of-nothing
  (loaded (str "(declare declared-first)\n"
               "(rec/defchecks small [xs]\n"
               "  rec/checks\n"
               "  (few [] (< (count xs) 3))\n"
               "  (declared-first [] (some? xs)))\n")
          (fn [nsym err]
            (is (= "" err))
            (is (check-of-bundle? nsym 'few 'small))
            (is (check-of-bundle? nsym 'declared-first 'small) "a declared var with no value is free"))))

(deftest a-refused-bundle-warns-of-nothing
  (loaded (str "(defn sized [xs] (count xs))\n"
               "(def refused (try (eval '(rec/defchecks small [xs] rec/checks (sized [missing] true)))\n"
               "                  (catch Exception e (ex-message (ex-cause e)))))\n")
          (fn [nsym err]
            (is (= "" err))
            (is (fn? (value nsym 'sized)))
            (is (string? (value nsym 'refused))))))

(def ^:private bundle-to-copy
  (str "(rec/defchecks small [xs]\n"
       "  rec/checks\n"
       "  (few [] (< (count xs) 3)))\n"))

(deftest a-copy-s-check-that-replaces-a-def-warns-and-is-defined
  (loaded (str bundle-to-copy
               "(def held 1)\n"
               "(rec/defcopy copied small {few held})\n")
          (fn [nsym err]
            (is (= (str "WARNING: " nsym "/copied, check held: the check's var replaces #'" nsym "/held\n") err))
            (is (check-of-bundle? nsym 'held 'copied)))))

(deftest the-same-copy-evaluated-again-warns-of-nothing
  (loaded (str bundle-to-copy
               "(def held 1)\n"
               "(rec/defcopy copied small {few held})\n"
               "(rec/defcopy copied small {few held})\n")
          (fn [nsym err]
            (is (= 1 (count (re-seq #"WARNING" err))) err)
            (is (check-of-bundle? nsym 'held 'copied)))))

(deftest a-copy-s-check-named-like-a-referred-var-gets-clojure-s-warning-alone
  (loaded (str bundle-to-copy
               "(require '[clojure.string :refer [join]])\n"
               "(rec/defcopy copied small {few join})\n")
          (fn [nsym err]
            (is (= (str "WARNING: join already refers to: #'clojure.string/join in namespace: " nsym
                        ", being replaced by: #'" nsym "/join\n")
                   err))
            (is (check-of-bundle? nsym 'join 'copied)))))

(deftest a-copy-s-refusals-of-a-check-or-a-bundle-are-unchanged-and-warn-of-nothing
  (loaded (str bundle-to-copy
               "(rec/defchecks other [xs]\n"
               "  rec/checks\n"
               "  (taken [] (some? xs)))\n"
               "(defn refusal [form]\n"
               "  (try (eval form) nil (catch Exception e (ex-message (ex-cause e)))))\n"
               "(def refusals [(refusal '(rec/defcopy copied small {few taken}))\n"
               "               (refusal '(rec/defcopy copied small {few other}))])\n")
          (fn [nsym err]
            (is (= [(str nsym "/copied: new name taken would redefine " nsym "/taken")
                    (str nsym "/copied: new name other would redefine " nsym "/other")]
                   (value nsym 'refusals)))
            (is (= "" err))
            (is (check-of-bundle? nsym 'taken 'other)))))
