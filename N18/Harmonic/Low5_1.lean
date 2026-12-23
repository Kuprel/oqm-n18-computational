import N18.Harmonic.Catalog5
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs5_1 := (include_str "input/costs5_1.txt")

theorem lower5_1 :
    Tiny.checkLow ⟨0, 0, 0⟩ law5_1 small5 threshold5 costs5_1 = true := by
  native_decide

#print axioms lower5_1
end N18.Harmonic
