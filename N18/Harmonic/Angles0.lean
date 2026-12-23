import N18.Harmonic.HarmonicGrid
import N18.Harmonic.Catalog0

namespace N18.Harmonic

theorem verifiedAngles0 :
    (Angle.twoCheck (small0.lon.length/2) small0.lon &&
     Angle.twoCheck (large0.lon.length/2) large0.lon) = true := by
  native_decide

#print axioms verifiedAngles0
end N18.Harmonic
