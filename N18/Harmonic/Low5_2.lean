import N18.Harmonic.Catalog5
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs5_2 := (include_str "input/costs5_2.txt")

theorem lower5_2 :
    Tiny.checkLow ⟨0, 0, 0⟩ law5_2 small5 threshold5 costs5_2 = true := by
  native_decide

#print axioms lower5_2
end N18.Harmonic
