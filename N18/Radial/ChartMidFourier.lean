import N18.Radial.ChartMidEven

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

theorem even_bound {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) (x : ℝ) :
    |evenPart f x| ≤ M := by
  rw [evenPart,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((abs_add_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (by ring)))

theorem coefficient {n : ℕ} {a : Fin n → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (he : ∀ x, evenPart f x = ∑ i, a i * co i.val x)
    (j : Fin n) : |a j| ≤ 2*M := by
  have e : (∫ x in (0:ℝ)..π, evenPart f x * co j.val x) =
      a j * (if j.val = 0 then π else π/2) := by
    simp_rw [he,Finset.sum_mul,mul_assoc]
    rw [intervalIntegral.integral_finsetSum
      (f:=fun i x => a i * (co i.val x * co j.val x)) (fun i _ =>
      (continuous_const.mul ((co_cont _).mul (co_cont _))).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul,co_cross]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi => by
      simp [show i.val ≠ j.val from fun t => hi (Fin.ext t)])]
    simp
  have u : ‖∫ x in (0:ℝ)..π, evenPart f x * co j.val x‖ ≤ M * |π-0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (even_bound hf x)
  rw [Real.norm_eq_abs,e,abs_mul,sub_zero,abs_of_pos pi_pos] at u
  apply le_of_mul_le_mul_right _ pi_pos
  split at u
  · rw [abs_of_pos pi_pos] at u
    linarith only [u,mul_nonneg (abs_nonneg (a j)) pi_pos.le]
  · rw [abs_of_pos (by positivity : 0 < π/2)] at u
    linarith only [u]

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
