import N18.Radial.ChartFirstJetCache
import N18.Radial.ChartFirstFixedAngle

namespace N18.Radial.Fast.FixedAngle

/-- Allocate one vector of sine and cosine numerators for a complete run of angle ticks. -/
def table {n : Nat} (a : Fin n → Int) := cache fun i => corners (a i)

end N18.Radial.Fast.FixedAngle
