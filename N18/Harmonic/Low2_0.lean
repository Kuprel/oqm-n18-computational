import N18.Harmonic.Catalog2
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs2_0 := (include_str "input/costs2_0.txt")

theorem lower2_0 :
    Tiny.checkLow ⟨20002035940, -9999036091, 4⟩ law2_0 small2 threshold2 costs2_0 = true := by
  native_decide

#print axioms lower2_0
end N18.Harmonic
