import N18.Harmonic.Layout
import N18.Harmonic.Catalog4

namespace N18.Harmonic

def curve4 : Tiny.Curve := ⟨0, 0, 0⟩

theorem verifiedMap4 :
    (layout small4 &&
     layout large4 &&
     small4.lon.all curve4.check &&
     Law.check false law4_0 &&
     Law.check false law4_1 &&
     Law.check false law4_2 &&
     Law.check false law4_3 &&
     Law.check false law4_4 &&
     biasPair law4_0 law4_1 &&
     biasPair law4_1 law4_2 &&
     biasPair law4_2 law4_3 &&
     biasPair law4_3 law4_4) = true := by
  native_decide

#print axioms verifiedMap4
end N18.Harmonic
