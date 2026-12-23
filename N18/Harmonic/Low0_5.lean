import N18.Harmonic.Catalog0
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs0_5 := (include_str "input/costs0_5.txt")

theorem lower0_5 :
    Tiny.checkLow ⟨20002001781, -9999001940, 4⟩ law0_5 small0 threshold0 costs0_5 = true := by
  native_decide

#print axioms lower0_5
end N18.Harmonic
