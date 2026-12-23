import N18.Harmonic.Shield
import N18.Harmonic.Catalog0

namespace N18.Harmonic

def witness0_0 := (include_str "input/costs0_0.txt")
def witness0_1 := (include_str "input/costs0_1.txt")
def witness0_2 := (include_str "input/costs0_2.txt")
def witness0_3 := (include_str "input/costs0_3.txt")
def witness0_4 := (include_str "input/costs0_4.txt")
def witness0_5 := (include_str "input/costs0_5.txt")

theorem bounds0 :
    (Shield.protect true law0_0 law0_1 small0 witness0_0 witness0_1 &&
     Shield.protect true law0_1 law0_2 small0 witness0_1 witness0_2 &&
     Shield.protect true law0_2 law0_3 small0 witness0_2 witness0_3 &&
     Shield.protect true law0_3 law0_4 small0 witness0_3 witness0_4 &&
     Shield.protect true law0_4 law0_5 small0 witness0_4 witness0_5) = true := by
  native_decide

#print axioms bounds0
end N18.Harmonic
