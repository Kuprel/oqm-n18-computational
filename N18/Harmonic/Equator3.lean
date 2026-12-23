import N18.Harmonic.Guards3
import N18.Harmonic.Equator

namespace N18.Harmonic

theorem parameters3 :
    (decide (0 < threshold3) &&
     decide (law3_0.c = 160000) &&
     decide (law3_1.c = 161250) &&
     decide (law3_2.c = 162500) &&
     decide (law3_3.c = 163750) &&
     decide (law3_4.c = 165000) &&
     equator small3 witness3_0 &&
     equator small3 witness3_1 &&
     equator small3 witness3_2 &&
     equator small3 witness3_3 &&
     equator small3 witness3_4) = true := by
  native_decide

#print axioms parameters3
end N18.Harmonic
