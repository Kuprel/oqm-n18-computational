import N18.Harmonic.Layout
import N18.Harmonic.Catalog0

namespace N18.Harmonic

def curve0 : Tiny.Curve := ⟨20002001781, -9999001940, 4⟩

theorem verifiedMap0 :
    (layout small0 &&
     layout large0 &&
     small0.lon.all curve0.check &&
     Law.check true law0_0 &&
     Law.check true law0_1 &&
     Law.check true law0_2 &&
     Law.check true law0_3 &&
     Law.check true law0_4 &&
     Law.check true law0_5 &&
     biasPair law0_0 law0_1 &&
     biasPair law0_1 law0_2 &&
     biasPair law0_2 law0_3 &&
     biasPair law0_3 law0_4 &&
     biasPair law0_4 law0_5) = true := by
  native_decide

#print axioms verifiedMap0
end N18.Harmonic
