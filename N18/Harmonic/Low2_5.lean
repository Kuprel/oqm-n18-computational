import N18.Harmonic.Catalog2
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs2_5 := (include_str "input/costs2_5.txt")

theorem lower2_5 :
    Tiny.checkLow ⟨20002035940, -9999036091, 4⟩ law2_5 small2 threshold2 costs2_5 = true := by
  native_decide

#print axioms lower2_5
end N18.Harmonic
