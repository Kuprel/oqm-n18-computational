import N18.Radial.ChartTinyRejection

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole Real


def majorant (x : ℝ) := (2+11*x^2-4*x^4)/9

theorem upper_root {x : ℝ} (hx : |x| ≤ 1) : |x| ≤ majorant x := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (|x|-1/2)))
    (add_nonneg (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 2))
  have f : |x|^4 = x^4 := by rw [show 4 = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  unfold majorant
  linarith only [h,sq_abs x,f]

def shield (j : Fin 3) (y : ℝ) :=
  if j = 1 then (3 - 4*cos (4*y) + cos (8*y))/64 else
    (66 + 46*cos (4*y) - 4*cos (8*y) +
      (if j = 0 then (-1:ℝ) else 1)*(103*cos (2*y)+6*cos (6*y)-cos (10*y)))/576

theorem shield_cont (j : Fin 3) : Continuous (shield j) := by
  unfold shield
  split <;> fun_prop

theorem outer_ineq {x : ℝ} (hx : |x| ≤ 1) :
    max 0 ((1+x)^2/8 - 1/8) ≤ (x^2+2*x+(2+x)*majorant x)/16 := by
  have h := mul_le_mul_of_nonneg_left (upper_root hx)
    (by linarith only [(abs_le.mp hx).1] : 0 ≤ 2+x)
  rw [max_le_iff]
  rcases le_total 0 x with g|g
  · rw [abs_of_nonneg g] at h
    constructor <;> linarith only [h,g,sq_nonneg x]
  rw [abs_of_nonpos g] at h
  constructor <;> linarith only [h,mul_nonpos_of_nonpos_of_nonneg g
    (by linarith only [(abs_le.mp hx).1] : 0 ≤ 2+x)]

theorem shield_bounds (j : Fin 3) (y : ℝ) :
    max 0 (Cap.shape j (cos y^2) - 1/8) ≤ shield j y := by
  let x := cos (2*y)
  have h2 : cos y^2 = (1+x)/2 := by unfold x; rw [cos_two_mul]; ring
  have h4 : cos (4*y) = 2*x^2-1 := by rw [show 4*y=2*(2*y) by ring,cos_two_mul]
  have h6 : cos (6*y) = 4*x^3-3*x := by rw [show 6*y=3*(2*y) by ring,cos_three_mul]
  have h8 : cos (8*y) = 2*(2*x^2-1)^2-1 := by
    rw [show 8*y=2*(4*y) by ring,cos_two_mul,h4]
  have h10 : cos (10*y) = 2*(4*x^3-3*x)*(2*x^2-1)-x := by
    have e := two_mul_cos_mul_cos (6*y) (4*y)
    rw [show 6*y-4*y=2*y by ring,show 6*y+4*y=10*y by ring,h6,h4] at e
    change 2*(4*x^3-3*x)*(2*x^2-1) = x + _ at e
    linarith only [e]
  have hx : |x| ≤ 1 := abs_cos_le_one _
  rw [h2]
  fin_cases j
  · convert outer_ineq (x := -x) (by rwa [abs_neg]) using 1 <;>
      simp [Cap.shape,shield,h4,h6,h8,h10,majorant,show cos (2*y)=x from rfl] <;>
      ring_nf
  · simp [Cap.shape,shield,h4,h8]
    constructor <;> nlinarith only [sq_nonneg (2*x^2),sq_nonneg (2*x^2-2)]
  · convert outer_ineq hx using 1 <;>
      simp [Cap.shape,shield,h4,h6,h8,h10,majorant,show cos (2*y)=x from rfl] <;>
      ring_nf

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
