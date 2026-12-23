import N18.Radial.ChartTinyDeltaMidpoint
import N18.Radial.ChartTinyArchOffsetRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

theorem crossing {a b k t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    (t-k)^2 ≤ (max (k-a) (b-k))^2 := by
  let d := max (k-a) (b-k)
  have x : 0 ≤ d + (t-k) := by linarith only [ha,show k-a ≤ d from le_max_left ..]
  have y : 0 ≤ d - (t-k) := by linarith only [hb,show b-k ≤ d from le_max_right ..]
  change _ ≤ d^2
  linarith only [mul_nonneg x y]

theorem safe_cost {l h k : ℤ} {e z : ℚ} {t : ℝ}
    (ok : Midpoint.safe l h k e z = true)
    (hl : (l:ℝ) ≤ TinyNative.Delta.scale*t) (hh : (TinyNative.Delta.scale:ℝ)*t ≤ h) :
    0 ≤ (toQ k:ℝ) ∧
    (z:ℝ)*(toQ k:ℝ)^2 + 2*(toQ k:ℝ)*e*(27/2000) + (t-(toQ k:ℝ))^2 ≤ (toQ k:ℝ)^2 := by
  dsimp only [Midpoint.safe] at ok
  obtain ⟨hk,g⟩ := of_decide_eq_true ok
  have a : (toQ l:ℝ) ≤ t := by
    rwa [toQ_real,div_le_iff₀ scale_pos,mul_comm]
  have b : t ≤ (toQ h:ℝ) := by
    rwa [toQ_real,le_div_iff₀ scale_pos,mul_comm]
  have hg : ((z*(toQ k)^2 + 2*toQ k*e*(27/2000) + (max (toQ k-toQ l) (toQ h-toQ k))^2:ℚ):ℝ) ≤
      (((toQ k)^2:ℚ):ℝ) := Rat.cast_le.mpr g
  push_cast at hg
  refine ⟨?_,(add_le_add le_rfl (crossing a b)).trans hg⟩
  rw [toQ_real]
  exact div_nonneg (by exact_mod_cast hk.le) scale_pos.le

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
