import N18.Harmonic.Catalog2
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs2_4 := (include_str "input/costs2_4.txt")

theorem lower2_4 :
    Tiny.checkLow ⟨20002035940, -9999036091, 4⟩ law2_4 small2 threshold2 costs2_4 = true := by
  native_decide

#print axioms lower2_4
end N18.Harmonic
