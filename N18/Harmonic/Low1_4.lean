import N18.Harmonic.Catalog1
import N18.Harmonic.Tiny

namespace N18.Harmonic

def costs1_4 := (include_str "input/costs1_4.txt")

theorem lower1_4 :
    Tiny.checkLow ⟨20002020523, -9999020678, 4⟩ law1_4 small1 threshold1 costs1_4 = true := by
  native_decide

#print axioms lower1_4
end N18.Harmonic
