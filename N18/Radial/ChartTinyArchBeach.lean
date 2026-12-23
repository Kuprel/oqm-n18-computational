import N18.Radial.ChartTinyGulfPaid
import N18.Radial.ChartTinyArchStartPaid
import N18.Radial.ChartTinyArchStartMid
import N18.Radial.ChartTinyArchStartThird
import N18.Radial.ChartTinyArchStartFourth
import N18.Radial.ChartTinyArchStartFifth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Beach
open Starter

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hp' : 53/100 ≤ p) (hl : 999997/1000000 ≤ t)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E := by
  rcases le_total (1999999/2000000) t with h|h
  · exact Ridge.Gulf.paid hp hq ht hp' h he
  have hu : t ∈ Icc ((999997/1000000:ℚ):ℝ) ((1999999/2000000:ℚ):ℝ) := by
    push_cast; exact ⟨hl,h⟩
  have heq : true = true ↔ 99/100 ≤ t := by simp only [true_iff]; linarith only [hl]
  have h₀ : 60/1000 ≤ bias p := by unfold bias; linarith only [hp']
  rcases le_total (bias p) (62/1000) with u₁|l₁
  · exact Range.paid hp hq ht fifth_ok (by simp only [Starter.fifth]; push_cast; exact ⟨h₀,u₁⟩) hu heq he
  rcases le_total (bias p) (64/1000) with u₂|l₂
  · exact Range.paid hp hq ht fourth_ok (by simp only [fourth]; push_cast; exact ⟨l₁,u₂⟩) hu heq he
  rcases le_total (bias p) (66/1000) with u₃|l₃
  · exact Range.paid hp hq ht third_ok (by simp only [third]; push_cast; exact ⟨l₂,u₃⟩) hu heq he
  rcases le_total (bias p) (68/1000) with u₄|l₄
  · exact Range.paid hp hq ht mid_ok (by simp only [mid]; push_cast; exact ⟨l₃,u₄⟩) hu heq he
  exact Starter.paid hp hq ht (by unfold bias at l₄; linarith only [l₄]) hl h he

end Beach

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
