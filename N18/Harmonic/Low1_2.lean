import N18.Harmonic.Catalog1
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs1_2 := (include_str "input/costs1_2.txt")

theorem lower1_2 :
    Tiny.checkLow ⟨20002020523, -9999020678, 4⟩ law1_2 small1 threshold1 costs1_2 = true := by
  native_decide

#print axioms lower1_2
end N18.Harmonic
