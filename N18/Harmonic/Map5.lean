import N18.Harmonic.Layout
import N18.Harmonic.Catalog5

namespace N18.Harmonic

def curve5 : Tiny.Curve := ⟨0, 0, 0⟩

theorem verifiedMap5 :
    (layout small5 &&
     layout large5 &&
     small5.lon.all curve5.check &&
     Law.check false law5_0 &&
     Law.check false law5_1 &&
     Law.check false law5_2 &&
     Law.check false law5_3 &&
     Law.check false law5_4 &&
     Law.check false law5_5 &&
     biasPair law5_0 law5_1 &&
     biasPair law5_1 law5_2 &&
     biasPair law5_2 law5_3 &&
     biasPair law5_3 law5_4 &&
     biasPair law5_4 law5_5) = true := by
  native_decide

#print axioms verifiedMap5
end N18.Harmonic
