import N18.Radial.PlaneTurn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

open Filter
open scoped Topology

def spin (n : ℕ) (t : ℝ) (R : Frame) :=
  coord (north R) (-east R) t * (coord (east R) (north R) t)^n

theorem spin_cont (n : ℕ) (t : ℝ) : Continuous (spin n t) := by
  have hx := east_cont
  have hy := north_cont
  unfold spin coord
  fun_prop

theorem spin_const (n : ℕ) (t : ℝ) (h : ℝ → ℝ) :
    (∫ R, spin n t R * h (zed R) ∂uniform) =
    ∫ R, spin n 0 R * h (zed R) ∂uniform := by
  obtain ⟨L,k⟩ := turn_around t
  conv_rhs => rw [← N18.Frames.change L]
  simp only [spin,coord_zero,(k _).1,(k _).2.1,(k _).2.2]

theorem spin_lip (n : ℕ) (t : ℝ) (R : Frame) :
    |spin n t R-spin n 0 R| ≤ (2+2*(n:ℝ))*|t| := by
  let x := east R
  let y := north R
  let X := coord x y t
  let Y := coord y (-x) t
  have hx : |x| ≤ 1 := east_bound R
  have hy : |y| ≤ 1 := north_bound R
  obtain ⟨L,k⟩ := turn_around t
  have hX : |X| ≤ 1 := (congr_arg abs (k R).1.symm).le.trans (east_bound _)
  have hx' : |X-x| ≤ 2*|t| := by simpa using coord_dist hx hy t
  have hy' : |Y-y| ≤ 2*|t| := by simpa using coord_dist hy (by simpa using hx : |-x| ≤ 1) t
  have a := mul_le_of_le_one_right (abs_nonneg (Y-y)) (pow_le_one₀ (abs_nonneg _) hX (n:=n))
  have b := mul_le_of_le_one_left (abs_nonneg (X^n-x^n)) hy
  have c := (power_diff hX hx n).trans (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg n))
  simp only [spin,coord_zero]
  change |Y*X^n-y*x^n| ≤ _
  rw [show Y*X^n-y*x^n=(Y-y)*X^n+y*(X^n-x^n) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_mul]
  linarith only [a,b,c,hy']

def speed (n : ℕ) (R : Frame) :=
  (n+1:ℝ)*(east R)^n*(1-(zed R)^2) - (n+2:ℝ)*(east R)^(n+2)

theorem spin_deriv (n : ℕ) (R : Frame) :
    HasDerivAt (fun t => spin (n+1) t R) (speed n R) 0 := by
  have h := (coord_deriv (north R) (-east R)).mul
    ((coord_deriv (east R) (north R)).pow (n+1))
  simp only [Pi.pow_apply,coord_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
  unfold spin
  convert h using 1 <;> try rfl
  unfold speed
  rw [show east R ^ (n+2) = east R ^ n * east R ^ 2 by rw [pow_add],pow_succ (east R) n]
  linear_combination -(n+1:ℝ)*east R^n * sq_sample R

theorem times_weight {f : Frame → ℝ} (hf : Continuous f) {h : ℝ → ℝ}
    (hi : Integrable (fun R => h (zed R)) uniform) :
    Integrable (fun R => f R * h (zed R)) uniform := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (hi.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ fun R => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC R (mem_univ _)) (norm_nonneg _)

theorem speed_zero (n : ℕ) {h : ℝ → ℝ} (hi : Integrable (fun R => h (zed R)) uniform) :
    (∫ R, speed n R*h (zed R) ∂uniform) = 0 := by
  let D (t : ℝ) (R : Frame) := (spin (n+1) t R*h (zed R) - spin (n+1) 0 R*h (zed R))/t
  have ht (t) := times_weight (spin_cont (n+1) t) hi
  have hi' (t) : Integrable (D t) uniform := ((ht t).sub (ht 0)).div_const _
  have hz (t : ℝ) : (∫ R, D t R ∂uniform) = 0 := by
    unfold D
    rw [integral_div,integral_sub (ht t) (ht 0),spin_const,sub_self,zero_div]
  have hd : ∀ᵐ R ∂uniform, Tendsto (fun t => D t R) (𝓝[≠] 0)
      (𝓝 (speed n R*h (zed R))) := by
    refine ae_of_all _ fun R => ?_
    simpa only [D,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp ((spin_deriv n R).mul_const (h (zed R))))
  let C : ℝ := 2+2*((n+1:ℕ):ℝ)
  have lim : Tendsto (fun t => ∫ R, D t R ∂uniform) (𝓝[≠] 0)
      (𝓝 (∫ R, speed n R*h (zed R) ∂uniform)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun t => (hi' t).aestronglyMeasurable) ?_ (hi.abs.const_mul C) hd
    filter_upwards [self_mem_nhdsWithin] with t ht'
    refine ae_of_all _ fun R => ?_
    unfold D
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr ht'),← sub_mul,abs_mul,
      mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (spin_lip (n+1) t R) (abs_nonneg _)
  simp_rw [hz] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

end
end N18.Interpolation.LabelLaw.Ball
