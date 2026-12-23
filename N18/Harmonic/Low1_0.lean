import N18.Harmonic.Catalog1
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs1_0 := (include_str "input/costs1_0.txt")

theorem lower1_0 :
    Tiny.checkLow ⟨20002020523, -9999020678, 4⟩ law1_0 small1 threshold1 costs1_0 = true := by
  native_decide

#print axioms lower1_0
end N18.Harmonic
