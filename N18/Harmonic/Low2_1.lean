import N18.Harmonic.Catalog2
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs2_1 := (include_str "input/costs2_1.txt")

theorem lower2_1 :
    Tiny.checkLow ⟨20002035940, -9999036091, 4⟩ law2_1 small2 threshold2 costs2_1 = true := by
  native_decide

#print axioms lower2_1
end N18.Harmonic
