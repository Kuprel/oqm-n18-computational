import N18.Radial.ChartTinyCoastOuter
import N18.Radial.ChartTinyGulf600
import N18.Radial.ChartTinyGulf615
import N18.Radial.ChartTinyGulf630
import N18.Radial.ChartTinyGulf645
import N18.Radial.ChartTinyGulf660
import N18.Radial.ChartTinyGulf675

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

namespace Gulf

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hp' : 53/100 ≤ p) (hu : 1999999/2000000 ≤ t)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E := by
  have hb : 1 - ((↑(10/10000:ℚ):ℝ)^2)/2 ≤ t := by push_cast; linarith only [hu]
  have h600 : 600/10000 ≤ bias p := by unfold bias; linarith only [hp']
  rcases le_total (bias p) (615/10000) with h|h615
  · exact paid_case hp hq ht hp' checked600 (by push_cast; exact ⟨h600,h⟩) hb he
  rcases le_total (bias p) (630/10000) with h|h630
  · exact paid_case hp hq ht hp' checked615 (by push_cast; exact ⟨h615,h⟩) hb he
  rcases le_total (bias p) (645/10000) with h|h645
  · exact paid_case hp hq ht hp' checked630 (by push_cast; exact ⟨h630,h⟩) hb he
  rcases le_total (bias p) (660/10000) with h|h660
  · exact paid_case hp hq ht hp' checked645 (by push_cast; exact ⟨h645,h⟩) hb he
  rcases le_total (bias p) (675/10000) with h|h675
  · exact paid_case hp hq ht hp' checked660 (by push_cast; exact ⟨h660,h⟩) hb he
  rcases le_total (bias p) (690/10000) with h|h690
  · exact paid_case hp hq ht hp' checked675 (by push_cast; exact ⟨h675,h⟩) hb he
  exact Coast.paid hp hq ht (by linarith only [h690]) hu he

end Gulf
end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
