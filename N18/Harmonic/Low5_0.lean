import N18.Harmonic.Catalog5
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs5_0 := (include_str "input/costs5_0.txt")

theorem lower5_0 :
    Tiny.checkLow ⟨0, 0, 0⟩ law5_0 small5 threshold5 costs5_0 = true := by
  native_decide

#print axioms lower5_0
end N18.Harmonic
