import N18.Radial.ChartOuterComplete
import N18.Radial.ChartClosedEnds
import N18.Majority.Result535

namespace N18
/-- Exact one-bit simulation throughout the closed upper range. -/
theorem fifty_three_hundredths_projective {p : ℝ} (lo : 53/100 ≤ p) (hi : p ≤ 1) :
    Quantum.ProjectiveOneBit p := by
  rcases hi.eq_or_lt with h|h
  · exact closed_ends_projective (Or.inr h)
  rcases le_total p (107/200) with e|e
  · exact Interpolation.LabelLaw.Ball.Chart.Curvature.projective_outer lo e
  exact one_hundred_seven_two_hundredths_projective e h

end N18
