import N18.Harmonic.Catalog2
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs2_3 := (include_str "input/costs2_3.txt")

theorem lower2_3 :
    Tiny.checkLow ⟨20002035940, -9999036091, 4⟩ law2_3 small2 threshold2 costs2_3 = true := by
  native_decide

#print axioms lower2_3
end N18.Harmonic
