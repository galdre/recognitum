(ns recognitum.compiled-test
  "Types in a program compiled ahead of time. The program is under `test/compiled`. One JVM
  compiles it, and others run its class files: a JVM that compiled a type holds the type's
  class in memory, so it would find the class even where no file holds it."
  (:require
   [clojure.edn :as edn]
   [clojure.java.io :as io]
   [clojure.string :as str]
   [clojure.test :refer [deftest is testing use-fixtures]])
  (:import
   [java.io File]
   [java.nio.file Files]
   [java.nio.file.attribute FileAttribute]))

(def ^:private class-path (str/split (System/getProperty "java.class.path") (re-pattern File/pathSeparator)))

(defn- run-java
  "Runs `args` in a new JVM on the class path `path`; answers its `:exit`, `:out` and `:err`.
  Its temporary files, and its output until it ends, go to the folder `tmp`."
  [^File tmp path & args]
  (let [out (File/createTempFile "out" ".txt" tmp)
        err (File/createTempFile "err" ".txt" tmp)
        cmd (into [(str (io/file (System/getProperty "java.home") "bin" "java"))
                   "-Xmx512m" "-XX:-UsePerfData" (str "-Djava.io.tmpdir=" tmp)
                   "-cp" (str/join File/pathSeparator path)]
                  args)
        p   (.start (doto (ProcessBuilder. ^java.util.List cmd)
                      (.redirectOutput out)
                      (.redirectError err)))]
    (try
      (let [ended (.waitFor p 300 java.util.concurrent.TimeUnit/SECONDS)]
        {:exit (if ended (.exitValue p) :timeout) :out (slurp out) :err (slurp err)})
      (finally (.destroyForcibly p)))))

(defn- build
  "The forms that compile the program under the folder `dir`, into three class folders:

  - callers-first: the callers, which load the types' namespace, and then that namespace again;
  - types-first: the types' namespace, which is loaded by then, then the callers, and then the
    types' namespace again;
  - changed: a copy of callers-first in which a protocol was compiled again with one method
    more, and the types that implement it were not.

  The library's own classes go under `library`. It ends with what the program answers in the
  JVM that compiled it."
  [dir]
  (let [path #(str (io/file dir %))]
    `(do
       (binding [*compile-path* ~(path "library")] (compile '~'recognitum.core))
       (binding [*compile-path* ~(path "callers-first")]
         (run! compile '~'[shop.main shop.loaf shop.early]))
       (binding [*compile-path* ~(path "types-first")]
         (run! compile '~'[shop.protocol shop.loaf shop.uses shop.extends shop.methods shop.main shop.early]))
       (prn ((resolve '~'shop.main/results)))
       ;; types-first is on this JVM's class path, so this loads the class files just written
       (binding [*compile-path* ~(path "types-first")] (compile '~'shop.loaf))
       (binding [*compile-path* ~(path "changed") *compile-files* true]
         (clojure.lang.Compiler/compile
          (java.io.StringReader. ~(str/replace (slurp "test/compiled/shop/protocol.clj") "(plus [x y])" "(plus [x y]) (minus [x y])"))
          "shop/protocol.clj" "protocol.clj")))))

(defn- delete! [^File f]
  (run! #(.delete ^File %) (reverse (file-seq f))))

(defn- copy-missing!
  "Copies each file under the folder `from` that `to` lacks into `to`."
  [^File from ^File to]
  (doseq [^File f (file-seq from) :when (.isFile f)
          :let [target (io/file to (str (.relativize (.toPath from) (.toPath f))))]
          :when (not (.exists target))]
    (io/make-parents target)
    (io/copy f target)))

(def ^:private ^:dynamic *built* nil)

(use-fixtures :once
  (fn [run]
    (let [dir (.toFile (Files/createTempDirectory "compiled-test" (make-array FileAttribute 0)))]
      (try
        (doseq [d ["library" "callers-first" "types-first" "changed"]] (.mkdirs (io/file dir d)))
        (let [built (run-java dir (into ["test/compiled" (str (io/file dir "types-first")) (str (io/file dir "library"))]
                                        class-path)
                              "clojure.main" "-e" (pr-str (build dir)))]
          (copy-missing! (io/file dir "callers-first") (io/file dir "changed"))
          (binding [*built* (assoc built :dir dir)] (run)))
        (finally (delete! dir))))))

(defn- run-compiled
  "Runs the main class `main` with `args`, on the class files of the folder named `classes`,
  with no source on the class path. Answers what it printed, read, and its `:err`."
  [classes main & args]
  (let [dir (:dir *built*)
        {:keys [exit out err]} (apply run-java dir (into [(str (io/file dir classes)) (str (io/file dir "library"))]
                                                         (filter #(str/ends-with? % ".jar") class-path))
                                      main args)]
    (is (= 0 exit) err)
    {:answers (when (= 0 exit) (edn/read-string {:default (fn [t v] [t v])} out)) :err err}))

(def ^:private expected
  {:instance      [true false false true]
   :hint          [500 3]
   :extended      [:loaf :crumb]
   :multimethod   [:loaf :crumb]
   :own-methods   [500 501 "a loaf of 500 g" -1 (range 1 13)]
   :sealed        [true false true]
   :refused       [:recognitum/check-failed "seeds-fit" :recognitum/check-failed]
   :write         [[true true 200] :recognitum/check-failed :recognitum/check-failed :recognitum/check-failed]
   :proven-in     [false true true false]
   :printed       ["#shop.loaf/Loaf {:shop.loaf/weight 500, :shop.loaf/seeds :rye}" "#shop.loaf/Crumb {:shop.loaf/size 3}"]
   :defined-twice [true :recognitum/check-failed true :recognitum/check-failed]
   :redefined     [false true false true false true :recognitum/displaced-constructor]})

(deftest in-the-jvm-that-compiled-it
  (is (= 0 (:exit *built*)) (:err *built*))
  (is (not (str/includes? (:err *built*) "WARNING")) (:err *built*))
  (is (= expected (when (= 0 (:exit *built*)) (edn/read-string (last (str/split-lines (:out *built*))))))))

(deftest callers-compiled-before-the-types
  (let [{:keys [answers err]} (run-compiled "callers-first" "shop.main" (str (io/file "test/compiled/late_source.clj")))]
    (is (= expected (dissoc answers :source)))
    (is (not (str/includes? err "WARNING")) err)
    (testing "a namespace loaded from source by the compiled program defines a type, uses a compiled type, and
              defines a compiled type again"
      (is (= [[true true 50 50 500 :recognitum/check-failed]
              [false true false true false :recognitum/displaced 1000]]
             (:source answers))))))

(deftest types-compiled-before-the-callers
  (let [{:keys [answers err]} (run-compiled "types-first" "shop.main")]
    (is (= expected answers))
    (is (not (str/includes? err "WARNING")) err)))

(deftest a-class-loaded-before-its-definition-makes-nothing
  (let [{:keys [answers]} (run-compiled "types-first" "shop.early")
        refused 'java.lang.SecurityException]
    (is (= {:constructor [refused refused refused refused]
            :maker       refused
            :mark        [refused false]
            :install     refused
            :gate        nil
            :create      'clojure.lang.PersistentArrayMap
            :statics     ["create" "gate" "install"]
            :fields      []
            :then        [true true true]
            :again       [true true false false true :recognitum/displaced-constructor]}
           answers))))

(deftest a-class-file-that-does-not-match-is-not-used
  (let [{:keys [answers err]} (run-compiled "changed" "shop.main")]
    (is (str/includes? err "WARNING: the class file of shop.loaf.Loaf does not match its definition") err)
    (testing "the type itself works, from a class in memory"
      (is (= (select-keys expected [:own-methods :sealed :refused :proven-in :printed])
             (select-keys answers [:own-methods :sealed :refused :proven-in :printed]))))
    (testing "compiled code that names the class does not take the value for one of the file's class"
      (is (= [false false false false] (:instance answers)))
      (is (= '[java.lang.ClassCastException java.lang.ClassCastException] (:hint answers)))
      (is (= '[java.lang.IllegalArgumentException java.lang.IllegalArgumentException]
             (:extended answers))))))
