import N18.Radial.ChartTinyRect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Curvature Real Mesh


/-- Projection, meridian component, and the two coordinates before folding
to the original northern hemisphere. -/
def orient (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def side (r u : ℝ) := √(1-r^2) * cos (π*u)
def zCoord (D : Rotation) (r u : ℝ) := D.h*r + D.w*side r u
def xCoord (D : Rotation) (r u : ℝ) := D.ε*(D.w*r - D.h*side r u)
def foldSign (D : Rotation) (R : Frame) := orient (D.along R) * orient (zed R)

theorem orient_sq (x : ℝ) : orient x ^ 2 = 1 := by
  unfold orient
  split <;> norm_num

theorem orient_mul (x : ℝ) : orient x * x = |x| := by
  unfold orient
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_neg (by linarith)]

variable (D : Rotation) (R : Frame)

theorem rect_sphere : D.along R ^ 2 + D.slope R ^ 2 + north R ^ 2 = 1 := by
  unfold Rotation.along Rotation.slope
  linear_combination (zed R ^ 2 + D.ε ^ 2 * east R ^ 2) * D.norm +
    east R ^ 2 * D.unit + sq_sample R

theorem rect_range : rect D R ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  refine ⟨⟨abs_nonneg _,?_⟩,div_nonneg (arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).mpr (arccos_le_pi _)⟩
  change |D.along R| ≤ 1
  nlinarith only [rect_sphere D R,sq_abs (D.along R),sq_nonneg (D.slope R),
    sq_nonneg (north R),sq_nonneg (|D.along R|-1)]

private theorem side_calc {x y z : ℝ} (h : x^2+y^2+z^2=1) :
    side |x| (arccos (Phase.slope x * y)/π) = orient x * y := by
  have e : 1 - x^2 = y^2 + z^2 := by linarith only [h]
  have hb : |y| ≤ √(1-x^2) := by
    rw [e,le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [side,mul_div_cancel₀ _ pi_pos.ne',sq_abs]
  rcases (sqrt_nonneg (1-x^2)).eq_or_lt with h0|h0
  · have hy : y = 0 := abs_nonpos_iff.mp (hb.trans h0.ge)
    rw [← h0,hy,zero_mul,mul_zero]
  change √(1-x^2) * cos (arccos (orient x/√(1-x^2) * y)) = _
  have ho : |orient x| = 1 := by unfold orient; split <;> norm_num
  have hh : |orient x/√(1-x^2)*y| ≤ 1 := by
    rw [abs_mul,abs_div,ho,abs_of_pos h0,div_mul_eq_mul_div,one_mul,div_le_one h0]
    exact hb
  rw [cos_arccos (abs_le.mp hh).1 (abs_le.mp hh).2,
    ← mul_assoc,mul_div_cancel₀ _ h0.ne']

theorem rect_side : side (rect D R).1 (rect D R).2 = orient (D.along R) * D.slope R :=
  side_calc (rect_sphere D R)

theorem rect_z : zCoord D (rect D R).1 (rect D R).2 =
    orient (D.along R) * zed R := by
  rw [zCoord,rect_side,show (rect D R).1 = orient (D.along R) * D.along R from
    (orient_mul _).symm]
  linear_combination -orient (D.along R) * D.decomposed R

theorem rect_x : xCoord D (rect D R).1 (rect D R).2 =
    orient (D.along R) * east R := by
  rw [xCoord,rect_side,show (rect D R).1 = orient (D.along R) * D.along R from
    (orient_mul _).symm]
  generalize orient (D.along R) = u
  unfold Rotation.along Rotation.slope
  linear_combination u * D.ε ^ 2 * east R * D.norm + u * east R * D.unit

theorem fold_sq : foldSign D R ^ 2 = 1 := by
  rw [foldSign,mul_pow,orient_sq,orient_sq,one_mul]

theorem rect_height : Hats.height R =
    foldSign D R * zCoord D (rect D R).1 (rect D R).2 := by
  rw [rect_z,foldSign,Hats.height,← orient_mul]
  linear_combination -orient (zed R) * zed R * orient_sq (D.along R)

theorem rect_cap : (capAxis R).x =
    foldSign D R * xCoord D (rect D R).1 (rect D R).2 := by
  rw [rect_x,foldSign]
  have e : (capAxis R).x = orient (zed R) * east R := by
    unfold capAxis orient
    split <;> simp [axis,negAxis]
  rw [e]
  linear_combination -orient (zed R) * east R * orient_sq (D.along R)

theorem rect_cos : Phase.x R =
    foldSign D R * xCoord D (rect D R).1 (rect D R).2 /
    √(1-zCoord D (rect D R).1 (rect D R).2 ^ 2) := by
  rw [rect_x,rect_z,mul_pow,orient_sq,one_mul,foldSign,Phase.x]
  change orient (zed R) / √(1-zed R^2) * east R = _
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination -orient (zed R) * east R * orient_sq (D.along R)


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
