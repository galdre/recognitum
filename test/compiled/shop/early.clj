(ns shop.early
  "Loads a type's class before the namespace that defines the type, and tries to make a value,
  to mark a draft and to install a write; then loads the namespace."
  (:gen-class))

(defn- outcome [f]
  (try (f) (catch java.lang.reflect.InvocationTargetException e (class (.getCause e))) (catch Throwable e (class e))))

(defn -main [& _]
  (let [c      (Class/forName "shop.loaf.Loaf")
        draft  (.newInstance (Class/forName "shop.loaf.Loaf$Draft"))
        maker  (.newInstance (Class/forName "shop.loaf.Loaf$New"))
        data   {:shop.loaf/weight 1}
        static (fn [nm & args]
                 (let [^java.lang.reflect.Method m
                       (some (fn [^java.lang.reflect.Method m] (when (= nm (.getName m)) m)) (.getMethods c))]
                   (outcome #(.invoke m nil (object-array args)))))
        before {:constructor (for [k [nil (Object.) c :k]]
                               (outcome #(clojure.lang.Reflector/invokeConstructor c (object-array [k data]))))
                :maker       (outcome #(maker nil data))
                :mark        [(outcome #(.accept ^java.util.function.BiConsumer draft nil :check))
                              (.test ^java.util.function.Predicate draft :check)]
                :install     (static "install" nil (fn [& _]) (fn [& _]) nil nil)
                :gate        (static "gate")
                :create      (class (static "create" data))
                ;; the public static methods, and the public static fields
                :statics     (sort (for [^java.lang.reflect.Method m (.getDeclaredMethods c)
                                         :when (= 9 (bit-and 9 (.getModifiers m)))]
                                     (.getName m)))
                :fields      (vec (.getFields c))}
        make   (requiring-resolve 'shop.loaf/->Loaf)
        l      (make 500 :rye)
        sealed? (requiring-resolve 'recognitum.core/sealed?)
        ;; the definition that took the class of the file as its namespace loaded, run again
        [make-1 class-1] @(requiring-resolve 'shop.loaf/first-made)
        v1     (make-1 1)
        was    (sealed? v1)
        [make-2 class-2] ((requiring-resolve 'shop.loaf/made-again))
        v2     (make-2 2)]
    (prn (assoc before
                :then [(identical? c (class l)) (sealed? l) ((requiring-resolve 'shop.uses/loaf?) l)]
                :again [(identical? class-1 (Class/forName "shop.loaf.Again")) was
                        (identical? class-1 class-2) (sealed? v1) (sealed? v2)
                        (try (make-1 3) (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))]))))
