import N18.Harmonic.Layout
import N18.Harmonic.Catalog3

namespace N18.Harmonic

def curve3 : Tiny.Curve := ⟨0, 0, 0⟩

theorem verifiedMap3 :
    (layout small3 &&
     layout large3 &&
     small3.lon.all curve3.check &&
     Law.check false law3_0 &&
     Law.check false law3_1 &&
     Law.check false law3_2 &&
     Law.check false law3_3 &&
     Law.check false law3_4 &&
     biasPair law3_0 law3_1 &&
     biasPair law3_1 law3_2 &&
     biasPair law3_2 law3_3 &&
     biasPair law3_3 law3_4) = true := by
  native_decide

#print axioms verifiedMap3
end N18.Harmonic
