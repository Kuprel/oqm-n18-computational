import N18.Radial.PlaneTurn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase

def slope (z : ℝ) := (if 0 ≤ z then 1 else -1)/Real.sqrt (1-z^2)
def x (R : Frame) := slope (zed R)*east R
def y (R : Frame) := slope (zed R)*north R

theorem slope_meas : Measurable slope := by
  have hs : Measurable (fun z : ℝ => if 0 ≤ z then (1:ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  exact hs.div (show Continuous (fun z : ℝ => Real.sqrt (1-z^2)) by fun_prop).measurable

theorem x_meas : Measurable x := (slope_meas.comp zed_cont.measurable).mul east_cont.measurable
theorem y_meas : Measurable y := (slope_meas.comp zed_cont.measurable).mul north_cont.measurable

theorem size (R : Frame) :
    x R^2+y R^2 = 1 ∨ x R^2+y R^2 = 0 := by
  have h : east R^2+north R^2 = 1-zed R^2 := by linarith only [sq_sample R]
  have ha : 0 ≤ 1-zed R^2 := by rw [← h]; positivity
  rw [x,y,mul_pow,mul_pow,← mul_add,h,slope,div_pow,Real.sq_sqrt ha]
  rcases ha.eq_or_lt with e|e
  · right
    rw [← e,mul_zero]
  · left
    rw [div_mul_cancel₀ _ e.ne']
    split <;> norm_num

def cosine (R S : Frame) := x R*x S+y R*y S
def sine (R S : Frame) := y R*x S-x R*y S
def twice (R S : Frame) := cosine R S^2-sine R S^2
def four (R S : Frame) := twice R S^2-(2*cosine R S*sine R S)^2

theorem norm (R S : Frame) :
    cosine R S^2+sine R S^2 = 1 ∨ cosine R S^2+sine R S^2 = 0 := by
  rw [show cosine R S^2+sine R S^2 =
    (x R^2+y R^2)*(x S^2+y S^2) by unfold cosine sine;ring]
  rcases size R with h|h <;> rcases size S with k|k <;> simp [h,k]

theorem move (t : ℝ) : ∃ L : Frame,
    (∀ R : Frame, zed (L*R) = zed R) ∧
    ∀ R S : Frame,
      cosine (L*R) S = coord (cosine R S) (sine R S) t ∧
      sine (L*R) S = coord (sine R S) (-cosine R S) t := by
  obtain ⟨L,h⟩ := turn_around t
  refine ⟨L,fun R => (h R).2.2,fun R S => ?_⟩
  simp only [cosine,sine,x,y,(h R).1,(h R).2.1,(h R).2.2,coord]
  constructor <;> ring

theorem move_cosine : ∃ L : Frame, (∀ R : Frame, zed (L*R) = zed R) ∧
    ∀ R S : Frame, cosine (L*R) S = -cosine R S := by
  obtain ⟨L,hl,k⟩ := move Real.pi
  exact ⟨L,hl,fun R S => by simp [(k R S).1,coord]⟩

theorem move_twice : ∃ L : Frame, (∀ R : Frame, zed (L*R) = zed R) ∧
    ∀ R S : Frame, twice (L*R) S = -twice R S := by
  obtain ⟨L,hl,k⟩ := move (Real.pi/2)
  refine ⟨L,hl,fun R S => ?_⟩
  simp only [twice,(k R S).1,(k R S).2,coord,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

theorem move_four : ∃ L : Frame, (∀ R : Frame, zed (L*R) = zed R) ∧
    ∀ R S : Frame, four (L*R) S = -four R S := by
  obtain ⟨L,hl,k⟩ := move (Real.pi/4)
  refine ⟨L,hl,fun R S => ?_⟩
  have a : twice (L*R) S = 2*cosine R S*sine R S := by
    simp only [twice,(k R S).1,(k R S).2,coord,Real.cos_pi_div_four,Real.sin_pi_div_four]
    linear_combination cosine R S*sine R S*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have b : 2*cosine (L*R) S*sine (L*R) S = -twice R S := by
    simp only [twice,(k R S).1,(k R S).2,coord,Real.cos_pi_div_four,Real.sin_pi_div_four]
    linear_combination (sine R S^2-cosine R S^2)/2*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [four,four,a,b,neg_sq,neg_sub]

end Phase

end
end N18.Interpolation.LabelLaw.Ball
