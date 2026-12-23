import N18.Harmonic.Catalog4
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs4_0 := (include_str "input/costs4_0.txt")

theorem lower4_0 :
    Tiny.checkLow ⟨0, 0, 0⟩ law4_0 small4 threshold4 costs4_0 = true := by
  native_decide

#print axioms lower4_0
end N18.Harmonic
