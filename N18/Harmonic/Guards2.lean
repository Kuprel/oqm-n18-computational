import N18.Harmonic.Shield
import N18.Harmonic.Catalog2

namespace N18.Harmonic

def witness2_0 := (include_str "input/costs2_0.txt")
def witness2_1 := (include_str "input/costs2_1.txt")
def witness2_2 := (include_str "input/costs2_2.txt")
def witness2_3 := (include_str "input/costs2_3.txt")
def witness2_4 := (include_str "input/costs2_4.txt")
def witness2_5 := (include_str "input/costs2_5.txt")

theorem bounds2 :
    (Shield.protect true law2_0 law2_1 small2 witness2_0 witness2_1 &&
     Shield.protect true law2_1 law2_2 small2 witness2_1 witness2_2 &&
     Shield.protect true law2_2 law2_3 small2 witness2_2 witness2_3 &&
     Shield.protect true law2_3 law2_4 small2 witness2_3 witness2_4 &&
     Shield.protect true law2_4 law2_5 small2 witness2_4 witness2_5) = true := by
  native_decide

#print axioms bounds2
end N18.Harmonic
