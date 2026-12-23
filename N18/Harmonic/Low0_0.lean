import N18.Harmonic.Catalog0
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs0_0 := (include_str "input/costs0_0.txt")

theorem lower0_0 :
    Tiny.checkLow ⟨20002001781, -9999001940, 4⟩ law0_0 small0 threshold0 costs0_0 = true := by
  native_decide

#print axioms lower0_0
end N18.Harmonic
