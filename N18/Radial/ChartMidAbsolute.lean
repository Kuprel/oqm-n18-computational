import N18.Radial.ChartMidRule

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
open Real

variable {n : ℕ} {J : Rule n}

theorem abs_sample (h : J.Valid) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) :
    |J.sample f| ≤ C := by
  rw [abs_le]
  have hl := J.sample_mono h (f:=fun _ => -C) (g:=f) (fun x hx => (abs_le.mp (hf x hx)).1)
  rw [sample_const _ h] at hl
  exact ⟨hl,(J.sample_mono h (f:=f) (g:=fun _ => C) (fun x hx =>
    (abs_le.mp (hf x hx)).2)).trans_eq (J.sample_const h C)⟩

theorem error_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    J.error (fun x => f x - g x) = J.error f - J.error g := by
  simp only [error,sample,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),mul_sub,sum_sub_distrib]
  ring

theorem abs_error (h : J.Valid) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) :
    |J.error f| ≤ 2*C := by
  have b : ‖∫ t in (0:ℝ)..1, f t‖ ≤ C*|1-0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Real.norm_eq_abs]
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hf t ⟨ht.1.le,ht.2⟩
  simp only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] at b
  exact (abs_sub _ _).trans ((add_le_add b (abs_sample h hf)).trans_eq (by ring))

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
