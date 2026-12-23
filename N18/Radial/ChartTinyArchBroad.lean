import N18.Radial.ChartTinyArchIndividual
import N18.Radial.ChartTinyDeltaLimit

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

theorem square_cost {m a r B : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*m-B ≤ r*t^2+2*t*a) :
    (max 0 (m-a))^2 ≤ r*B := by
  rcases le_total 0 (m-a) with e|e
  · rw [max_eq_right e]
    let t := (m-a)/r
    have eq : t*r = m-a := div_mul_cancel₀ _ hr.ne'
    have h' := h t (div_nonneg e hr.le)
    have x : 2*t*(m-a)-B ≤ r*t^2 := by linarith only [h']
    rw [← eq] at x ⊢
    linarith only [mul_le_mul_of_nonneg_left x hr.le]
  rw [max_eq_left e]
  have hb : 0 ≤ B := by linarith only [h 0 le_rfl]
  simpa only [sq,zero_mul] using mul_nonneg hr.le hb

theorem ceiling {w v d x n r B : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hn : 0 ≤ n) (hr : 0 < r) (hd : 0 < w/r-d) (h : n^2 ≤ r*B) :
    d*n^2 + 2*x*v*n ≤ w*B + ((max 0 v)^2/(w/r-d))*x^2 := by
  let a := w/r-d
  have ha : 0 < a := hd
  have h₀ : w/r*n^2 ≤ w*B := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left h hw]
  have h₁ : 2*x*v*n ≤ 2*x*max 0 v*n := by
    apply mul_le_mul_of_nonneg_right _ hn
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
  have h₂ : 2*x*max 0 v*n ≤ a*n^2 + ((max 0 v)^2/a)*x^2 := by
    apply le_of_mul_le_mul_right _ ha
    rw [add_mul,mul_right_comm (_/a),div_mul_cancel₀ _ ha.ne']
    linarith only [sq_nonneg (a*n-x*max 0 v)]
  dsimp only [a] at h₂
  linarith only [h₀,h₁,h₂]

theorem broad_ok {w v d r : ℚ} {x n B : ℝ}
    (ok : 0 ≤ TinyNative.Delta.Bound.broad w d r v)
    (hw : 0 ≤ (w:ℝ)) (hx : 0 ≤ x) (hn : 0 ≤ n)
    (hr : 0 < (r:ℝ)) (h : n^2 ≤ (r:ℝ)*B) :
    (d:ℝ)*n^2 + 2*x*v*n ≤ (w:ℝ)*B +
      (toQ (TinyNative.Delta.Bound.broad w d r v):ℝ)*x^2 := by
  dsimp only [TinyNative.Delta.Bound.broad] at ok ⊢
  split at ok
  case isFalse => omega
  rename_i hp
  rw [if_pos hp]
  have hd : 0 < (w:ℝ)/r-d := by exact_mod_cast hp
  refine (ceiling (d := d) (v := v) hw hx hn hr hd h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)))
  rw [toQ_real,le_div_iff₀ scale_pos]
  have e := (clipped ((max 0 v)^2/(w/r-d))).2
  push_cast at e
  exact e

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
