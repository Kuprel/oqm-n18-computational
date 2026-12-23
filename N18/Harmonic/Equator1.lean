import N18.Harmonic.Guards1
import N18.Harmonic.Equator

namespace N18.Harmonic

theorem parameters1 :
    (decide (0 < threshold1) &&
     decide (law1_0.c = 145000) &&
     decide (law1_1.c = 146250) &&
     decide (law1_2.c = 147500) &&
     decide (law1_3.c = 148750) &&
     decide (law1_4.c = 150000) &&
     equator small1 witness1_0 &&
     equator small1 witness1_1 &&
     equator small1 witness1_2 &&
     equator small1 witness1_3 &&
     equator small1 witness1_4) = true := by
  native_decide

#print axioms parameters1
end N18.Harmonic
