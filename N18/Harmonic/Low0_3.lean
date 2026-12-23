import N18.Harmonic.Catalog0
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs0_3 := (include_str "input/costs0_3.txt")

theorem lower0_3 :
    Tiny.checkLow ⟨20002001781, -9999001940, 4⟩ law0_3 small0 threshold0 costs0_3 = true := by
  native_decide

#print axioms lower0_3
end N18.Harmonic
