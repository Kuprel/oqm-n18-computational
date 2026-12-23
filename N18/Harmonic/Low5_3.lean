import N18.Harmonic.Catalog5
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs5_3 := (include_str "input/costs5_3.txt")

theorem lower5_3 :
    Tiny.checkLow ⟨0, 0, 0⟩ law5_3 small5 threshold5 costs5_3 = true := by
  native_decide

#print axioms lower5_3
end N18.Harmonic
