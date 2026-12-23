import N18.Radial.ChartTinyArchBooked
import N18.Radial.ChartTinyDeltaCurve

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

theorem homogeneous {D V W Z a x n g : ℝ}
    (ha : 0 < a) (hx : 0 ≤ x)
    (h : ∀ y, 0 ≤ y → safe D (V*y) W (Z*y^2) n n g) :
    safe D (V*x) W (Z*x^2) (a*n) (a*n) (a^2*g) := by
  have u := h (x/a) (div_nonneg hx ha.le)
  unfold safe at u ⊢
  field_simp at u
  linarith only [u]

set_option maxHeartbeats 600000 in
theorem first_price {D V W Z M d q c B x : ℝ}
    (hd : 0 ≤ D) (hv : 0 ≤ V) (hw : 0 ≤ W) (hz : 0 ≤ Z) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hm : 0 ≤ M) (hk : M < d*q)
    (h : ∀ y : ℝ, 0 ≤ y → y ≤ q → 2*y*M-B ≤ d*y^2)
    (h₁ : ∀ y : ℝ, 0 ≤ y →
      safe D (V*y) W (Z*y^2) (max 0 (d*q-c)) (max 0 (d*q-c)) (q*(d*q))) :
    safe D (V*x) W (Z*x^2) (max 0 (M-c)) (max 0 (M-c)) B := by
  rcases hm.eq_or_lt with ha|ha
  · have hb : 0 ≤ B := by linarith only [h 0 le_rfl hq]
    rw [← ha, max_eq_left (sub_nonpos.mpr hc)]
    simp only [safe,mul_zero,add_zero]
    positivity
  let a := M/(d*q)
  have hs := ha.trans hk
  have hg : 0 < a := div_pos ha hs
  have hl : a ≤ 1 := (div_le_iff₀ hs).mpr (by simpa only [one_mul] using hk.le)
  have he : a*(d*q) = M := div_mul_cancel₀ _ hs.ne'
  have hu := h (a*q) (mul_nonneg hg.le hq) (mul_le_of_le_one_left hq hl)
  rw [← he] at hu
  refine widen hd (mul_nonneg hv hx) hw (le_max_left ..) ?_ ?_ (homogeneous hg hx h₁)
  · refine max_le (mul_nonneg hg.le (le_max_left ..)) ?_
    linarith only [he,mul_le_of_le_one_left hc hl,
      mul_le_mul_of_nonneg_left (le_max_right 0 (d*q-c)) hg.le]
  linarith only [hu]

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
