import N18.Harmonic.Shield
import N18.Harmonic.Catalog1

namespace N18.Harmonic

def witness1_0 := (include_str "input/costs1_0.txt")
def witness1_1 := (include_str "input/costs1_1.txt")
def witness1_2 := (include_str "input/costs1_2.txt")
def witness1_3 := (include_str "input/costs1_3.txt")
def witness1_4 := (include_str "input/costs1_4.txt")

theorem bounds1 :
    (Shield.protect true law1_0 law1_1 small1 witness1_0 witness1_1 &&
     Shield.protect true law1_1 law1_2 small1 witness1_1 witness1_2 &&
     Shield.protect true law1_2 law1_3 small1 witness1_2 witness1_3 &&
     Shield.protect true law1_3 law1_4 small1 witness1_3 witness1_4) = true := by
  native_decide

#print axioms bounds1
end N18.Harmonic
