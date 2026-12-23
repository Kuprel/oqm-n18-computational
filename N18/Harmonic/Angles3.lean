import N18.Harmonic.SingleGrid
import N18.Harmonic.Catalog3

namespace N18.Harmonic

theorem verifiedAngles3 :
    (Angle.oneCheck (small3.lon.length/2) small3.lon &&
     Angle.oneCheck (large3.lon.length/2) large3.lon) = true := by
  native_decide

#print axioms verifiedAngles3
end N18.Harmonic
