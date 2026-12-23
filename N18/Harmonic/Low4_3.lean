import N18.Harmonic.Catalog4
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs4_3 := (include_str "input/costs4_3.txt")

theorem lower4_3 :
    Tiny.checkLow ⟨0, 0, 0⟩ law4_3 small4 threshold4 costs4_3 = true := by
  native_decide

#print axioms lower4_3
end N18.Harmonic
