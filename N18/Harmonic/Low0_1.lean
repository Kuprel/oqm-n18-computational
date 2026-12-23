import N18.Harmonic.Catalog0
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs0_1 := (include_str "input/costs0_1.txt")

theorem lower0_1 :
    Tiny.checkLow ⟨20002001781, -9999001940, 4⟩ law0_1 small0 threshold0 costs0_1 = true := by
  native_decide

#print axioms lower0_1
end N18.Harmonic
