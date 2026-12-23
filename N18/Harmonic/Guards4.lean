import N18.Harmonic.Shield
import N18.Harmonic.Catalog4

namespace N18.Harmonic

def witness4_0 := (include_str "input/costs4_0.txt")
def witness4_1 := (include_str "input/costs4_1.txt")
def witness4_2 := (include_str "input/costs4_2.txt")
def witness4_3 := (include_str "input/costs4_3.txt")
def witness4_4 := (include_str "input/costs4_4.txt")

theorem bounds4 :
    (Shield.protect false law4_0 law4_1 small4 witness4_0 witness4_1 &&
     Shield.protect false law4_1 law4_2 small4 witness4_1 witness4_2 &&
     Shield.protect false law4_2 law4_3 small4 witness4_2 witness4_3 &&
     Shield.protect false law4_3 law4_4 small4 witness4_3 witness4_4) = true := by
  native_decide

#print axioms bounds4
end N18.Harmonic
