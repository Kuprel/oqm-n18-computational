import N18.Harmonic.Catalog1
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs1_1 := (include_str "input/costs1_1.txt")

theorem lower1_1 :
    Tiny.checkLow ⟨20002020523, -9999020678, 4⟩ law1_1 small1 threshold1 costs1_1 = true := by
  native_decide

#print axioms lower1_1
end N18.Harmonic
