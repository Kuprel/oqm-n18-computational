import N18.Radial.ChartNorthSlope
import N18.Radial.ChartTests

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Real Mesh Threshold


theorem high_rho : high.shape.ρ = 79/100 := by
  change ((79/100:ℚ):ℝ) = _
  norm_num

theorem wide_rho : wide.shape.ρ = 79/100 := by
  change ((79/100:ℚ):ℝ) = _
  norm_num

variable {p t : ℝ} {R : Frame} (ht : t ∈ Icc (0:ℝ) 1) (hR : Interior R)
include ht hR

theorem inner_bound (hp : 1/2 ≤ p) (hq : p ≤ 53/100) :
    19/25 * max (2*(bias p*Hats.height R)) (bias p*Hats.height R + |beam (bias p) t R|) ≤
      surface high (3/50) (bias p) t true true (latitude R) (longitude R) := by
  apply surface_lower hp (by linarith) ht hR high high_rho
  · norm_num
  · unfold bias
    constructor <;> linarith
  · norm_num
  · unfold bias
    linarith

theorem outer_bound (hp : 53/100 ≤ p) (hq : p ≤ 107/200) :
    157/200 * max (2*(bias p*Hats.height R)) (bias p*Hats.height R + |beam (bias p) t R|) ≤
      surface wide (7/100) (bias p) t true true (latitude R) (longitude R) := by
  apply surface_lower (by linarith) (by linarith) ht hR wide wide_rho
  · norm_num
  · unfold bias
    constructor <;> linarith
  · norm_num
  · unfold bias
    linarith

theorem outer_floor (hp : 53/100 ≤ p) (hq : p ≤ 107/200)
    {l : ℝ} (hl : l ≤ bias p) :
    157/100*l*Hats.height R ≤
      surface wide (7/100) (bias p) t true true (latitude R) (longitude R) := by
  have h : 0 ≤ Hats.height R := abs_nonneg _
  have f := mul_le_mul_of_nonneg_right hl h
  apply le_trans _ (outer_bound ht hR hp hq)
  have m := le_max_left (2*(bias p*Hats.height R)) (bias p*Hats.height R + |beam (bias p) t R|)
  linarith only [f,m]

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
