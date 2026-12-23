import N18.Harmonic.Catalog5
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs5_4 := (include_str "input/costs5_4.txt")

theorem lower5_4 :
    Tiny.checkLow ⟨0, 0, 0⟩ law5_4 small5 threshold5 costs5_4 = true := by
  native_decide

#print axioms lower5_4
end N18.Harmonic
