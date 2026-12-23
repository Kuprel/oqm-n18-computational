import N18.Harmonic.Catalog0
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs0_4 := (include_str "input/costs0_4.txt")

theorem lower0_4 :
    Tiny.checkLow ⟨20002001781, -9999001940, 4⟩ law0_4 small0 threshold0 costs0_4 = true := by
  native_decide

#print axioms lower0_4
end N18.Harmonic
