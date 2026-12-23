import N18.Harmonic.Catalog4
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs4_2 := (include_str "input/costs4_2.txt")

theorem lower4_2 :
    Tiny.checkLow ⟨0, 0, 0⟩ law4_2 small4 threshold4 costs4_2 = true := by
  native_decide

#print axioms lower4_2
end N18.Harmonic
