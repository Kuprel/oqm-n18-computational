import N18.Radial.ChartMidHead

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


namespace Envelope

def factor (d top : ℝ) : ℝ :=
  if top ≤ 0 then 0 else if top ≤ d then top / (top+d)^2 else 1/(4*d)

theorem contact {x d top : ℝ} (hd : 0 < d) (ht : x ≤ top) :
    max x 0 ≤ factor d top * (x+d)^2 := by
  unfold factor
  split
  · next h => rw [max_eq_right (ht.trans h),zero_mul]
  split
  · next h e =>
    simpa only [sub_zero,mul_zero,add_zero,zero_add] using
      hinge_endpoint x 0 d top ht (lt_of_not_ge h) (by simpa only [mul_zero,zero_add] using e)
  · have h := hinge_square x 0 d (by simpa only [zero_add] using hd)
    rw [sub_zero,zero_add] at h
    rwa [div_mul_eq_mul_div,one_mul]

def dir (flip : Bool) : ℝ := if flip then -1 else 1

def prior (flip : Bool) : ℝ := if flip then 1 else 0

theorem majorant {x d top a : ℝ} (flip : Bool) (hd : 0 < d)
    (ht : dir flip * x ≤ top) (ha : factor d top ≤ a) :
    max x 0 ≤ a*x^2 + (prior flip + 2*dir flip*d*a)*x + a*d^2 := by
  have e := (contact hd ht).trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  cases flip
  · simp only [dir,prior,Bool.false_eq_true,if_false,one_mul] at e ⊢
    linarith only [e]
  · have z := hinge_flip x 0
    simp only [dir,prior,if_true,neg_one_mul,sub_zero,neg_zero] at e z ⊢
    linarith only [e,z]

end Envelope

end Moment
end
end N18.Interpolation.Shells
