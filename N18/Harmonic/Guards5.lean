import N18.Harmonic.Shield
import N18.Harmonic.Catalog5

namespace N18.Harmonic

def witness5_0 := (include_str "input/costs5_0.txt")
def witness5_1 := (include_str "input/costs5_1.txt")
def witness5_2 := (include_str "input/costs5_2.txt")
def witness5_3 := (include_str "input/costs5_3.txt")
def witness5_4 := (include_str "input/costs5_4.txt")
def witness5_5 := (include_str "input/costs5_5.txt")

theorem bounds5 :
    (Shield.protect false law5_0 law5_1 small5 witness5_0 witness5_1 &&
     Shield.protect false law5_1 law5_2 small5 witness5_1 witness5_2 &&
     Shield.protect false law5_2 law5_3 small5 witness5_2 witness5_3 &&
     Shield.protect false law5_3 law5_4 small5 witness5_3 witness5_4 &&
     Shield.protect false law5_4 law5_5 small5 witness5_4 witness5_5) = true := by
  native_decide

#print axioms bounds5
end N18.Harmonic
