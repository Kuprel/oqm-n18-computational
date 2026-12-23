import N18.Radial.ChartMidCompleteInner
import N18.Radial.ChartAdaptiveSelectedRange

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
open N18.Radial N18.Frames Set

theorem selectedLarge (f : First.Selected) (pr : Adaptive.Sector.Prices)
    {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 1/200 < bias p) : Larger (Offers.paid hp hq ht) :=
  Adaptive.Sector.large f innerNodes pr hp hq ht hb

theorem selectedInner (small : Adaptive.Sector.Small) (f : First.Selected) (pr : Adaptive.Sector.Prices)
    {p : ℝ} (lo : 201/400 < p) (hi : p ≤ 53/100) : Quantum.ProjectiveOneBit p :=
  Adaptive.Sector.inner small f innerNodes pr lo hi

theorem selectedThrough535 (small : Adaptive.Sector.Small) (f : First.Selected) (pr : Adaptive.Sector.Prices)
    (outer : Bridge.smallChecks) {p : ℝ} (lo : 201/400 < p) (hi : p ≤ 107/200) :
    Quantum.ProjectiveOneBit p :=
  Adaptive.Sector.through535 small f innerNodes pr outer lo hi

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
