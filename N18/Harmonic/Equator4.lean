import N18.Harmonic.Guards4
import N18.Harmonic.Equator

namespace N18.Harmonic

theorem parameters4 :
    (decide (0 < threshold4) &&
     decide (law4_0.c = 165000) &&
     decide (law4_1.c = 166250) &&
     decide (law4_2.c = 167500) &&
     decide (law4_3.c = 168750) &&
     decide (law4_4.c = 170000) &&
     equator small4 witness4_0 &&
     equator small4 witness4_1 &&
     equator small4 witness4_2 &&
     equator small4 witness4_3 &&
     equator small4 witness4_4) = true := by
  native_decide

#print axioms parameters4
end N18.Harmonic
