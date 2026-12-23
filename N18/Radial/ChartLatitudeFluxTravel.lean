import N18.Radial.ChartLatitudeFluxScale
import N18.Radial.ChartLatitudeFluxWhole

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

def Travel (K : Bank.Rates) (T : Tilt) (l r : ℝ) (v : Axis → ℝ) :=
  ∀ (D E : Rotation) (a b : ℝ), -T.c ≤ a → b ≤ T.c → a ≤ b →
    track T a = D.h → track T b = E.h → l ≤ D.h → E.h ≤ r →
    0 < D.w → 0 < E.w → D.ε = 1 → E.ε = 1 →
    Transit K D E (fun i => (b-a)/(1-T.c^2) * v i)

namespace Travel
variable {K : Bank.Rates} {T : Tilt} {l r m : ℝ} {v w : Axis → ℝ}

theorem of_limited (h : Limited K l r v)
    (hh : ∀ i j, partner i → partner j → K i j = 0)
    (hn : ∀ i, 0 ≤ v i) (hw : ∀ i, metric l r * v i ≤ w i) : Travel K T l r w := by
  intro D E a b ha hb hab hd he hl hr d e f g
  have g₁ := track_mono ha hab
  rw [hd,he] at g₁
  have g₂ := metric_bound (x:=D.h) (y:=E.h) ⟨hl,g₁.trans hr⟩ ⟨hl.trans g₁,hr⟩
  rw [← hd,← he] at g₂
  have g₃ := weight ha hb hab g₂
  rw [hd,he] at g₃
  refine (h.full hh hn D E hl hr g₁ d e f g).widen ?_
  intro i
  refine (mul_le_mul_of_nonneg_right g₃ (hn i)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw i)
    (div_nonneg (sub_nonneg.mpr hab) (span_pos T).le)

theorem widen (h : Travel K T l r v) (hv : ∀ i, v i ≤ w i) : Travel K T l r w := by
  intro D E a b ha hb hab hd he hl hr d e f g
  refine (h D E a b ha hb hab hd he hl hr d e f g).widen ?_
  exact fun i => mul_le_mul_of_nonneg_left (hv i)
    (div_nonneg (sub_nonneg.mpr hab) (span_pos T).le)

end Travel

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
