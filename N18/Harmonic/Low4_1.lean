import N18.Harmonic.Catalog4
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs4_1 := (include_str "input/costs4_1.txt")

theorem lower4_1 :
    Tiny.checkLow ⟨0, 0, 0⟩ law4_1 small4 threshold4 costs4_1 = true := by
  native_decide

#print axioms lower4_1
end N18.Harmonic
