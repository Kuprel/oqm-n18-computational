import N18.Harmonic.Catalog1
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs1_3 := (include_str "input/costs1_3.txt")

theorem lower1_3 :
    Tiny.checkLow ⟨20002020523, -9999020678, 4⟩ law1_3 small1 threshold1 costs1_3 = true := by
  native_decide

#print axioms lower1_3
end N18.Harmonic
