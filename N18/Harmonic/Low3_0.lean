import N18.Harmonic.Catalog3
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs3_0 := (include_str "input/costs3_0.txt")

theorem lower3_0 :
    Tiny.checkLow ⟨0, 0, 0⟩ law3_0 small3 threshold3 costs3_0 = true := by
  native_decide

#print axioms lower3_0
end N18.Harmonic
