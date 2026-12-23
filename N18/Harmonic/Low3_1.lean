import N18.Harmonic.Catalog3
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs3_1 := (include_str "input/costs3_1.txt")

theorem lower3_1 :
    Tiny.checkLow ⟨0, 0, 0⟩ law3_1 small3 threshold3 costs3_1 = true := by
  native_decide

#print axioms lower3_1
end N18.Harmonic
