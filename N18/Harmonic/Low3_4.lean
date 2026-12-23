import N18.Harmonic.Catalog3
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs3_4 := (include_str "input/costs3_4.txt")

theorem lower3_4 :
    Tiny.checkLow ⟨0, 0, 0⟩ law3_4 small3 threshold3 costs3_4 = true := by
  native_decide

#print axioms lower3_4
end N18.Harmonic
