import N18.Radial.ChartTinyCoastCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

namespace Coast

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : 69/1000 ≤ bias p) (hu : 1999999/2000000 ≤ t)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E := by
  apply outer_paid hp hq ht _ checked _ _ he
  · unfold bias at hc
    linarith only [hc]
  · unfold bias at hc ⊢
    push_cast
    constructor <;> linarith only [hc,hq]
  change 1 - (((1/1000:ℚ):ℝ))^2/2 ≤ t
  push_cast
  linarith only [hu]

end Coast
end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
