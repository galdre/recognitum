(ns shop.protocol
  "Protocols of a program that recognitum.compiled-test compiles ahead of time.")

(defprotocol Weighed
  (grams [x])
  (plus [x y]))

(defprotocol Shown
  (shown [x]))

(defprotocol Many
  "Enough methods that a hash map of them has an order of its own."
  (m1 [x]) (m2 [x]) (m3 [x]) (m4 [x]) (m5 [x]) (m6 [x]) (m7 [x]) (m8 [x]) (m9 [x])
  (m10 [x]) (m11 [x]) (m12 [x]))
