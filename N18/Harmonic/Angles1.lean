import N18.Harmonic.HarmonicGrid
import N18.Harmonic.Catalog1

namespace N18.Harmonic

theorem verifiedAngles1 :
    (Angle.twoCheck (small1.lon.length/2) small1.lon &&
     Angle.twoCheck (large1.lon.length/2) large1.lon) = true := by
  native_decide

#print axioms verifiedAngles1
end N18.Harmonic
