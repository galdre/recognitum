(ns recognitum.proof.key-class.class-files
  "The class files of a key-class definition, for code that is compiled ahead of time.

  Compiled code links to a type's class by its name, through the loader of its own classes.
  So the classes of a definition that is being compiled are also written under
  `*compile-path*`, and the compiled definition, when it runs, takes its classes from there.
  Compiled code may load a value class before the definition runs: a namespace finds the
  classes that its forms name before it requires anything.

  A definition is known here by its *site*, the class of the function that makes it. The
  compiler names each such class anew, so the name tells one compilation of one definition
  from every other. The value class in the file holds a stamp: the site's name, and a digest
  of the bytes of all the definition's classes.

  - [[stamp]] makes the stamp;
  - [[writing?]] and [[write!]] decide on the files and write them;
  - [[compiled]] finds the value class that a compiled definition may take."
  (:import [clojure.lang Compiler DynamicClassLoader]
           [java.lang.reflect Field]
           [java.security MessageDigest]))

(set! *warn-on-reflection* true)

(def stamp-field
  "The name of the value class's static field that holds the stamp."
  "STAMP")

(defn stamp
  "The stamp of the definition that `site` makes, whose classes have the bytes `classes`, each
  `[internal-name bytes]`, with no stamp in them."
  [^Class site classes]
  (let [digest (MessageDigest/getInstance "SHA-256")]
    (doseq [[_ ^bytes b] classes] (.update digest b))
    (str (.getName site) " " (.toString (BigInteger. 1 (.digest digest)) 16))))

(defn- in-memory?
  "Whether the loader of `site` looks a class up in memory, among the classes that running code
  defined, before it looks for a file. Code loaded from source has such a loader."
  [^Class site]
  (instance? DynamicClassLoader (.getClassLoader site)))

(defn writing?
  "Whether the definition that `site` makes is being compiled ahead of time."
  [site]
  (boolean (and site *compile-files* (in-memory? site))))

(defn write!
  "Writes `classes`, each `[internal-name bytes]`, under `*compile-path*`, in order."
  [classes]
  (doseq [[^String n ^bytes b] classes] (Compiler/writeClassFile n b)))

(defn- stamp-of
  "The stamp that the value class `c` holds, or nil."
  [^Class c]
  (try (.get (doto ^Field (.getDeclaredField c stamp-field) (.setAccessible true)) nil)
       (catch NoSuchFieldException _ nil)))

(defn- warn-unused!
  "Says on `*err*` that the class file of `n` does not match its definition."
  [n why]
  (binding [*out* *err*]
    (println (str "WARNING: the class file of " n " does not match its definition (" why "), so it is not"
                  " used, and compiled code that names the class, as in instance?, a type hint or"
                  " extend-protocol, may not recognize the type's values. Compile the application again, from an empty class folder"))))

(defn compiled
  "The value class named `n` that the compiled definition made by `site` may take: the one
  that the loader of `site` finds, where it holds the stamp `expected` and implements each of
  `interfaces`, the very classes. Else nil:

  - where `site` is nil or was loaded from source;
  - where there is no class file, or the file is another definition's, as where one namespace
    defines the type twice;
  - where the file is this definition's and does not match it, or cannot be linked. An
    interface has changed, or another version of the library compiled it. Then it also prints
    a warning to `*err*`, except where the JVM that is compiling holds its own classes of the
    interfaces in memory."
  [^Class site ^String n ^String expected interfaces]
  (when (and site (not (in-memory? site)))
    (try
      (let [c     (Class/forName n false (.getClassLoader site))
            found (stamp-of c)]
        (cond
          (not (and found (.startsWith ^String found (str (.getName site) " ")))) nil
          (not= expected found) (warn-unused! n "it was compiled from another shape or by another version of recognitum")
          (not-every? #(.isAssignableFrom ^Class % c) interfaces)
          ;; a JVM that compiles holds in memory the interfaces that it compiled, and may load
          ;; the definition from the class files that it wrote: nothing is wrong with those
          (when-not *compile-files* (warn-unused! n "it implements another class of an interface"))
          :else c))
      (catch ClassNotFoundException _ nil)
      (catch LinkageError e (warn-unused! n (str e))))))
