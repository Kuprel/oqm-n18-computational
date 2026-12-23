import N18.Harmonic.SingleGrid
import N18.Harmonic.Catalog5

namespace N18.Harmonic

theorem verifiedAngles5 :
    (Angle.oneCheck (small5.lon.length/2) small5.lon &&
     Angle.oneCheck (large5.lon.length/2) large5.lon) = true := by
  native_decide

#print axioms verifiedAngles5
end N18.Harmonic
