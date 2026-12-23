import N18.Harmonic.Catalog4
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs4_4 := (include_str "input/costs4_4.txt")

theorem lower4_4 :
    Tiny.checkLow ⟨0, 0, 0⟩ law4_4 small4 threshold4 costs4_4 = true := by
  native_decide

#print axioms lower4_4
end N18.Harmonic
