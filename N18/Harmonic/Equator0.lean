import N18.Harmonic.Guards0
import N18.Harmonic.Equator

namespace N18.Harmonic

theorem parameters0 :
    (decide (0 < threshold0) &&
     decide (law0_0.c = 140000) &&
     decide (law0_1.c = 141000) &&
     decide (law0_2.c = 142000) &&
     decide (law0_3.c = 143000) &&
     decide (law0_4.c = 144000) &&
     decide (law0_5.c = 145000) &&
     equator small0 witness0_0 &&
     equator small0 witness0_1 &&
     equator small0 witness0_2 &&
     equator small0 witness0_3 &&
     equator small0 witness0_4 &&
     equator small0 witness0_5) = true := by
  native_decide

#print axioms parameters0
end N18.Harmonic
