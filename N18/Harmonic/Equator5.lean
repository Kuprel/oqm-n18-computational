import N18.Harmonic.Guards5
import N18.Harmonic.Equator

namespace N18.Harmonic

theorem parameters5 :
    (decide (0 < threshold5) &&
     decide (law5_0.c = 170000) &&
     decide (law5_1.c = 172000) &&
     decide (law5_2.c = 174000) &&
     decide (law5_3.c = 176000) &&
     decide (law5_4.c = 178000) &&
     decide (law5_5.c = 180000) &&
     equator small5 witness5_0 &&
     equator small5 witness5_1 &&
     equator small5 witness5_2 &&
     equator small5 witness5_3 &&
     equator small5 witness5_4 &&
     equator small5 witness5_5) = true := by
  native_decide

#print axioms parameters5
end N18.Harmonic
