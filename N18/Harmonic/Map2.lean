import N18.Harmonic.Layout
import N18.Harmonic.Catalog2

namespace N18.Harmonic

def curve2 : Tiny.Curve := ⟨20002035940, -9999036091, 4⟩

theorem verifiedMap2 :
    (layout small2 &&
     layout large2 &&
     small2.lon.all curve2.check &&
     Law.check true law2_0 &&
     Law.check true law2_1 &&
     Law.check true law2_2 &&
     Law.check true law2_3 &&
     Law.check true law2_4 &&
     Law.check true law2_5 &&
     biasPair law2_0 law2_1 &&
     biasPair law2_1 law2_2 &&
     biasPair law2_2 law2_3 &&
     biasPair law2_3 law2_4 &&
     biasPair law2_4 law2_5) = true := by
  native_decide

#print axioms verifiedMap2
end N18.Harmonic
