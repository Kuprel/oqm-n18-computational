import N18.Radial.ChartLatitudeDescentG
import N18.Radial.ChartOuterHigh

namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.DescentGEnd
open N18.Interpolation.LabelLaw.Ball.Chart
/-- One classical bit simulates every projective statistic for these parameters. -/
theorem simulated {p : ℝ} (hp : (1007000/2000000:ℝ) ≤ p) (hq : p ≤ 1) :
    Quantum.ProjectiveOneBit p := by
  rcases le_total p (53/100) with h|h
  · refine Latitude.Dawn.through535 (Latitude.Dawn.within DescentG.cover (by decide)) ?_ (h.trans (by norm_num))
    refine le_trans (le_of_eq ?_) hp
    norm_num [Mesh.rad]
  · exact N18.fifty_three_hundredths_projective h hq
end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.DescentGEnd
