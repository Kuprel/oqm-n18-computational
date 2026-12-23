import N18.Radial.FrameAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

theorem plane_turn (v u : Direction) (z : Direction) (hu : dot u v = 0) (hz : dot z v = 0)
    (hy : dot z u = 0) (t : ℝ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x, lin v (L x) = coord (lin v x) (lin u x) t ∧
      lin u (L x) = coord (lin u x) (-lin v x) t ∧ lin z (L x) = lin z x := by
  let w := Real.cos (t/2) • vec v + Real.sin (t/2) • vec u
  have hv : dot v u = 0 := by simpa [dot,mul_comm] using hu
  have hw : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      vec_inner,hu,hv,dot_self]
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  have hs : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t/2)
  have hc : Real.cos t = 2 * Real.cos (t/2)^2 - 1 := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.cos_two_mul (t/2)
  refine ⟨(ℝ ∙ w).reflection.trans (ℝ ∙ vec v).reflection, fun x => ?_⟩
  simp only [LinearIsometryEquiv.trans_apply,reflect_lin,dot_self,hu,coord]
  simp only [lin,Submodule.reflection_singleton_apply,RCLike.ofReal_real_eq_id,id_eq,
    hw,div_one,two_smul ℕ,inner_sub_right,
    inner_add_right,real_inner_smul_right]
  simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    vec_inner,hv,hu,dot_self,hs,hc,hz,hy]
  refine ⟨?_,?_,?_⟩
  · ring
  · linear_combination -2 * ⟪vec u,x⟫_ℝ * Real.sin_sq_add_cos_sq (t/2)
  · ring

theorem turn_around (t : ℝ) : ∃ L : Frame, ∀ R : Frame,
    east (L * R) = coord (east R) (north R) t ∧
    north (L * R) = coord (north R) (-east R) t ∧
    zed (L * R) = zed R := by
  obtain ⟨L,h⟩ := plane_turn first second pole (by norm_num [dot,first,second])
    (by norm_num [dot,pole,first]) (by norm_num [dot,pole,second]) t
  exact ⟨L,fun R => h (sample R)⟩

theorem east_bound (R : Frame) : |east R| ≤ 1 :=
  (lin_bound first _).trans_eq (sample_unit R)

theorem north_bound (R : Frame) : |north R| ≤ 1 :=
  (lin_bound second _).trans_eq (sample_unit R)

theorem power_diff {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |a^n-b^n| ≤ (n:ℝ)*|a-b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show a^n*a-b^n*b=(a^n-b^n)*a+b^n*(a-b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,Nat.cast_succ]
    have h1 := mul_le_of_le_one_right (abs_nonneg (a^n-b^n)) ha
    have h2 := mul_le_of_le_one_left (abs_nonneg (a-b))
      (pow_le_one₀ (abs_nonneg b) hb (n:=n))
    linarith only [h1,h2,ih]

end
end N18.Interpolation.LabelLaw.Ball
