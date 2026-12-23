import N18.Radial.ChartOuterLarger
import N18.Radial.ChartLatitudeRailThrough815000
import N18.Radial.ChartTinyArchThrough185000

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Mesh


/-- The two tilt estimates overlap at the southern edge of the cap. -/
theorem smallComplete : Bridge.smallChecks := by
  refine Latitude.Area.close Latitude.RailThrough815000.passed ?_
  intro p t hp h ht he E hh
  exact Tiny.Arch.Cruise.through185000 hp h.2 ht h.1
    (le_trans (by norm_num [rad]) he) hh

theorem projective_outer {p : ℝ} (lo : 53/100 ≤ p) (hi : p ≤ 107/200) :
    Quantum.ProjectiveOneBit p := remainingSmall smallComplete lo hi


end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
