import N18.Harmonic.HarmonicGrid
import N18.Harmonic.Catalog2

namespace N18.Harmonic

theorem verifiedAngles2 :
    (Angle.twoCheck (small2.lon.length/2) small2.lon &&
     Angle.twoCheck (large2.lon.length/2) large2.lon) = true := by
  native_decide

#print axioms verifiedAngles2
end N18.Harmonic
