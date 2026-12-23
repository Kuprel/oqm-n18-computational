import N18.Harmonic.Shield
import N18.Harmonic.Catalog3

namespace N18.Harmonic

def witness3_0 := (include_str "input/costs3_0.txt")
def witness3_1 := (include_str "input/costs3_1.txt")
def witness3_2 := (include_str "input/costs3_2.txt")
def witness3_3 := (include_str "input/costs3_3.txt")
def witness3_4 := (include_str "input/costs3_4.txt")

theorem bounds3 :
    (Shield.protect false law3_0 law3_1 small3 witness3_0 witness3_1 &&
     Shield.protect false law3_1 law3_2 small3 witness3_1 witness3_2 &&
     Shield.protect false law3_2 law3_3 small3 witness3_2 witness3_3 &&
     Shield.protect false law3_3 law3_4 small3 witness3_3 witness3_4) = true := by
  native_decide

#print axioms bounds3
end N18.Harmonic
