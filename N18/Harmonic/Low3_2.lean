import N18.Harmonic.Catalog3
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs3_2 := (include_str "input/costs3_2.txt")

theorem lower3_2 :
    Tiny.checkLow ⟨0, 0, 0⟩ law3_2 small3 threshold3 costs3_2 = true := by
  native_decide

#print axioms lower3_2
end N18.Harmonic
