import N18.Harmonic.SingleGrid
import N18.Harmonic.Catalog4

namespace N18.Harmonic

theorem verifiedAngles4 :
    (Angle.oneCheck (small4.lon.length/2) small4.lon &&
     Angle.oneCheck (large4.lon.length/2) large4.lon) = true := by
  native_decide

#print axioms verifiedAngles4
end N18.Harmonic
