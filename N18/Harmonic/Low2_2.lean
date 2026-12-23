import N18.Harmonic.Catalog2
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs2_2 := (include_str "input/costs2_2.txt")

theorem lower2_2 :
    Tiny.checkLow ⟨20002035940, -9999036091, 4⟩ law2_2 small2 threshold2 costs2_2 = true := by
  native_decide

#print axioms lower2_2
end N18.Harmonic
