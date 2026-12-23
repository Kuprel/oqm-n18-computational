import N18.Majority.SphericalAxis

/-! # Estimates in latitude and longitude for absolute projections -/
noncomputable section
namespace N18.Majority.Spherical
open Real Wheel Mean
open Quadrature (step)

theorem test_limited (a b d z : ℝ) : Limited (test a b d z) :=
  ((((Limited.const _).mul (Limited.cosine id)).add ((Limited.const _).mul
    (show Limited (sin : ℝ → ℝ) from ⟨1,abs_sin_le_one⟩))).add (Limited.const _)).absolute

theorem test_periodic (a b d z : ℝ) : Function.Periodic (test a b d z) (2*π) := by
  intro x
  simp only [test,cos_add_two_pi,sin_add_two_pi]

theorem test_shift (a b d z θ φ : ℝ) :
    |test a b d z θ - test a b d z φ| ≤ (|a|+|b|) * |θ-φ| := by
  unfold test
  refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
  rw [add_sub_add_right_eq_sub,add_sub_add_comm,← mul_sub,← mul_sub,add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg (radius_pos _)]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (radius_le _))
      (abs_cos_sub_cos_le θ φ) (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul,abs_mul,abs_of_nonneg (radius_pos _)]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (radius_le _))
      (abs_sin_sub_sin_le θ φ) (abs_nonneg _) (abs_nonneg _)

theorem test_height (a b d x y θ : ℝ) :
    |test a b d x θ - test a b d y θ| ≤
      (|a|+|b|)*|radius x - radius y| + |d| * |x-y| := by
  unfold test
  refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
  rw [add_sub_add_comm,add_sub_add_comm,← sub_mul,← sub_mul,← mul_sub,← mul_sub,← mul_sub,add_mul]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  · rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  · rw [abs_mul]

theorem mean_continuous (a b d : ℝ) : Continuous (fun z => longitude (test a b d z)) := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  let f (z : ℝ) := (|a|+|b|)*|radius z - radius x| + |d| * |z-x|
  have hf : Continuous f := by unfold f radius; fun_prop
  have hk : f x = 0 := by simp [f]
  obtain ⟨δ,hd,h⟩ := Metric.continuous_iff.mp hf x ε he
  refine ⟨δ,hd,fun z e => ?_⟩
  have l := h z e
  rw [hk,Real.dist_eq,sub_zero] at l
  rw [Real.dist_eq,← longitude.sub]
  exact (longitude.bound (test_height a b d z x)).trans_lt ((le_abs_self (f z)).trans_lt l)

theorem polygon_error (a b d z φ : ℝ) (m : ℕ) [NeZero m] :
    |longitude (test a b d z) -
      equip (CircleIx m) (fun i => test a b d z (angle i + φ))| ≤
    (|a|+|b|) * step m := by
  have hf := test_limited a b d z
  rw [← phase_shift hf φ, decompose m (periodic_add (test_periodic a b d z) φ)
    (hf.pre (fun θ => θ+φ)), ← (equip _).sub]
  apply Mean.bound
  intro i
  rw [← (drift m).fixed (test a b d z (angle i + φ)),← (drift m).sub]
  apply Mean.bound
  intro y
  refine (test_shift _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show angle i + y.val + φ - (angle i + φ) = y.val by ring]
  exact y.property

#print axioms mean_continuous
#print axioms polygon_error
end N18.Majority.Spherical
