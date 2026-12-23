import N18.Harmonic.Catalog0
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs0_2 := (include_str "input/costs0_2.txt")

theorem lower0_2 :
    Tiny.checkLow ⟨20002001781, -9999001940, 4⟩ law0_2 small0 threshold0 costs0_2 = true := by
  native_decide

#print axioms lower0_2
end N18.Harmonic
