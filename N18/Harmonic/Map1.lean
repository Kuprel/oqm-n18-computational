import N18.Harmonic.Layout
import N18.Harmonic.Catalog1

namespace N18.Harmonic

def curve1 : Tiny.Curve := ⟨20002020523, -9999020678, 4⟩

theorem verifiedMap1 :
    (layout small1 &&
     layout large1 &&
     small1.lon.all curve1.check &&
     Law.check true law1_0 &&
     Law.check true law1_1 &&
     Law.check true law1_2 &&
     Law.check true law1_3 &&
     Law.check true law1_4 &&
     biasPair law1_0 law1_1 &&
     biasPair law1_1 law1_2 &&
     biasPair law1_2 law1_3 &&
     biasPair law1_3 law1_4) = true := by
  native_decide

#print axioms verifiedMap1
end N18.Harmonic
