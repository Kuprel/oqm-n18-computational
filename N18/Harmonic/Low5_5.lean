import N18.Harmonic.Catalog5
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs5_5 := (include_str "input/costs5_5.txt")

theorem lower5_5 :
    Tiny.checkLow ⟨0, 0, 0⟩ law5_5 small5 threshold5 costs5_5 = true := by
  native_decide

#print axioms lower5_5
end N18.Harmonic
