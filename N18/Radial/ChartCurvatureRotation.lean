import N18.Radial.ChartCurvatureMoment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

structure Rotation where
  h : ℝ
  w : ℝ
  ε : ℝ
  norm : h^2+w^2=1
  unit : ε^2=1

namespace Rotation
variable (D : Rotation)

def along (R : Frame) := D.h * zed R + D.ε * D.w * east R
def slope (R : Frame) := D.w * zed R - D.ε * D.h * east R

theorem decomposed (R : Frame) : zed R = D.h * D.along R + D.w * D.slope R := by
  unfold along slope
  linear_combination -zed R * D.norm

theorem invariant (f : ℝ → ℝ → ℝ) :
    (∫ R, f (D.along R) (D.slope R) ∂uniform) = ∫ R, f (zed R) (east R) ∂uniform := by
  let a : Direction := ⟨D.ε * D.w,0,D.h,by rw [mul_pow,D.unit]; linarith only [D.norm]⟩
  let b : Direction := ⟨-D.ε * D.h,0,D.w,by rw [mul_pow,neg_sq,D.unit]; linarith only [D.norm]⟩
  have o : dot b a = 0 := by
    simp only [dot,b,a]
    linear_combination -D.h*D.w*D.unit
  have A (R : Frame) : dot a (axis R) = D.along R := by simp [dot,a,axis,along,add_comm]
  have B (R : Frame) : dot b (axis R) = D.slope R := by simp [dot,b,axis,slope]; ring
  have u := flatten b a (s := 1) (by simp [o]) (fun y x => f x y)
  simpa only [o,A,B,one_mul,zero_mul,add_zero] using u

theorem continuous_along : Continuous D.along := by
  unfold along
  exact (continuous_const.mul zed_cont).add (continuous_const.mul east_cont)

theorem continuous_slope : Continuous D.slope := by
  unfold slope
  exact (continuous_const.mul zed_cont).sub (continuous_const.mul east_cont)

end Rotation

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
