import N18.Harmonic.Catalog3
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs3_3 := (include_str "input/costs3_3.txt")

theorem lower3_3 :
    Tiny.checkLow ⟨0, 0, 0⟩ law3_3 small3 threshold3 costs3_3 = true := by
  native_decide

#print axioms lower3_3
end N18.Harmonic
