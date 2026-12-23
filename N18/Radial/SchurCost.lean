import N18.Radial.Schur

namespace N18.Interpolation.Schur
noncomputable section

/-- Twice the integrated price of an interval starting at zero.
The price is constant up to the breakpoint, then increases linearly. -/
def twiceCost (a h z x : ℝ) : ℝ :=
  2 * h * z * x + a * (max 0 (x-z))^2

theorem twiceCost_nonneg {a h z x : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hz : 0 ≤ z) (hx : 0 ≤ x) : 0 ≤ twiceCost a h z x := by
  unfold twiceCost
  positivity

private theorem support {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    2*v*x-v^2 ≤ (max 0 x)^2 := by
  have ht := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) x) hv
  linarith only [ht, sq_nonneg (max 0 x - v)]

/-- The tangent argument covers both a fixed lower bound for the normalized
height and a minimum attained in the interior. -/
theorem north_tangent {a h z x t : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (ht : t ≤ 1)
    (side : 0 ≤ (h - a*(1-t))*(z-t*x)) :
    (2*h*t + a*(1-t)^2)*x^2 ≤ twiceCost a h z x := by
  have e := support (mul_nonneg (sub_nonneg.mpr ht) hx) (x-z)
  have hs := mul_nonneg side hx
  unfold twiceCost
  linarith only [mul_le_mul_of_nonneg_left e ha, hs]

theorem north_boundary {a h z x t : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (ht : t ≤ 1) (hz : t*x ≤ z) (hh : a*(1-t) ≤ h) :
    (2*h*t + a*(1-t)^2)*x^2 ≤ twiceCost a h z x :=
  north_tangent ha hx ht (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hz))

theorem north_interior {a h z x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (a - (a-h)^2/a)*x^2 ≤ twiceCost a h z x := by
  have eq : h - a*(1-(1-h/a)) = 0 := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ ha.ne', sub_self]
  have h' := north_tangent (h := h) (z := z) ha.le hx
    (sub_le_self 1 (div_nonneg hh ha.le)) (by rw [eq,zero_mul])
  convert h' using 1
  field_simp
  ring

/-- If the entire interval fits below the lower bound on height, a linear
price gives a quadratic bound using the available width. -/
theorem north_plateau {a h z x d r : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hd : 0 ≤ d) (hz : d ≤ z) (hx : 0 ≤ x) (hr : x ≤ r) (hp : 0 < r) :
    (2*h*d/r)*x^2 ≤ twiceCost a h z x := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  have e := mul_le_mul_of_nonneg_left (mul_le_mul hz hr hx (hd.trans hz)) (mul_nonneg hh hx)
  unfold twiceCost
  linarith only [e,mul_nonneg (mul_nonneg ha (sq_nonneg (max 0 (x-z)))) hp.le]

theorem scaled_cost {w x r f m : ℝ} (hr : 0 ≤ r)
    (he : 1 ≤ r*m) (hc : m*x^2 ≤ 2*f) :
    (w*x)^2 ≤ w*r*(2*(w*f)) := by
  have h : 1*x^2 ≤ r*(2*f) := (mul_le_mul_of_nonneg_right he (sq_nonneg x)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc hr)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg w)]

/-- If the price is below the flat part of the secondary cost, there
is no positive surplus, regardless of the selected width. -/
theorem other_low {b d x p : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hp : p ≤ 2*b*d) : 2*x*p - twiceCost b (2*b) d x ≤ 0 := by
  have f := mul_le_mul_of_nonneg_left hp hx
  unfold twiceCost
  linarith only [f, mul_nonneg hb (sq_nonneg (max 0 (x-d)))]

/-- A supporting line for the cost at the positive optimal width. -/
theorem other_high {b d x p : ℝ} (hb : 0 < b) (hp : 2*b*d ≤ p) :
    2*x*p - twiceCost b (2*b) d x ≤ p^2/b-2*d*p := by
  let t := p/b
  have et : p = b*t := (mul_div_cancel₀ _ hb.ne').symm
  have h : 0 ≤ t-2*d := by
    exact sub_nonneg.mpr ((le_div_iff₀ hb).mpr (by linarith only [hp]))
  have e := mul_le_mul_of_nonneg_left (support h (x-d)) hb.le
  have ep : p^2/b = b*t^2 := by
    rw [div_eq_iff hb.ne', et]
    ring
  rw [ep, et]
  unfold twiceCost
  linarith only [e]

/-- Uniform quadratic weight for secondary labels. The price cap is an
upper bound for the actual exposure. The reciprocal constraint is only
needed if some positive surplus is possible. -/
theorem other_capped {b d x p r z : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hp : p ≤ r)
    (hat : 2*b*d < r → 1/b - 2*d/r ≤ z) :
    2*x*p - twiceCost b (2*b) d x ≤ z*p^2 := by
  rcases le_or_gt p (2*b*d) with hl|hl
  · exact (other_low hb.le hx hl).trans (mul_nonneg hz (sq_nonneg _))
  have ht : 0 < p := lt_of_le_of_lt (by positivity) hl
  have h' := div_le_div_of_nonneg_left (show 0 ≤ 2*d by positivity) ht hp
  have hz' := le_trans (sub_le_sub_left h' (1/b)) (hat (hl.trans_le hp))
  calc
    _ ≤ p^2/b - 2*d*p := other_high hb hl.le
    _ = (1/b-2*d/p)*p^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hz' (sq_nonneg _)

theorem scaled_gain {w p x f z : ℝ} (hw : 0 ≤ w)
    (hc : 2*x*p - 2*f ≤ z*p^2) :
    2*(w*x*p - w*f) ≤ w*z*p^2 := by
  linarith only [mul_le_mul_of_nonneg_left hc hw]

end
end N18.Interpolation.Schur
