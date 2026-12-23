import N18.Harmonic.Guards2
import N18.Harmonic.Equator

namespace N18.Harmonic

theorem parameters2 :
    (decide (0 < threshold2) &&
     decide (law2_0.c = 150000) &&
     decide (law2_1.c = 152000) &&
     decide (law2_2.c = 154000) &&
     decide (law2_3.c = 156000) &&
     decide (law2_4.c = 158000) &&
     decide (law2_5.c = 160000) &&
     equator small2 witness2_0 &&
     equator small2 witness2_1 &&
     equator small2 witness2_2 &&
     equator small2 witness2_3 &&
     equator small2 witness2_4 &&
     equator small2 witness2_5) = true := by
  native_decide

#print axioms parameters2
end N18.Harmonic
