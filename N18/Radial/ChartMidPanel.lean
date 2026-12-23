import N18.Radial.ChartMidRule

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
open Real

variable {n N : ℕ} {J : Rule n} {f : ℝ → ℝ} {M ε h : ℝ}

theorem spectrum_bound (hf : Spectrum N f) (hb : ∀ x, |f x| ≤ M)
    (ht : ∀ i : Fin (N+1), |J.error (fun t => co i.val (h*t))| ≤ ε) :
    |J.error (fun t => evenPart f (h*t))| ≤ (N+1:ℝ)*(2*M*ε) := by
  obtain ⟨a,ha⟩ := hf.even_sum
  have hp (i : Fin (N+1)) := coefficient hb ha i
  have hc (i : Fin (N+1)) : Continuous (fun t => co i.val (h*t)) :=
    (co_cont _).comp (continuous_const.mul continuous_id)
  simp_rw [ha]
  rw [J.error_sum a _ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 2*M*ε) fun i _ => ?_).trans_eq (by simp)
  rw [abs_mul]
  exact mul_le_mul (hp i) (ht i) (abs_nonneg _) ((abs_nonneg _).trans (hp i))

def panel (f : ℝ → ℝ) (m r x : ℝ) := (f (m+r*x) + f (m-r*x))/2

theorem split_panel (hf : Continuous f) (m r : ℝ) :
    (∫ t in m-r..m+r, f t) = 2*r*(∫ t in (0:ℝ)..1, panel f m r t) := by
  have el := intervalIntegral.mul_integral_comp_add_mul (a:=0) (b:=1) (f:=f) (-r) m
  have er := intervalIntegral.mul_integral_comp_add_mul (a:=0) (b:=1) (f:=f) r m
  simp only [mul_zero,mul_one,add_zero,neg_mul,← sub_eq_add_neg] at el er
  have h : Continuous (fun t => f (m+r*t)) := by fun_prop
  have g : Continuous (fun t => f (m-r*t)) := by fun_prop
  unfold panel
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (m-r) m)
    (hf.intervalIntegrable m (m+r)),intervalIntegral.integral_div,
    intervalIntegral.integral_add (h.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    intervalIntegral.integral_symm (a:=m) (b:=m-r)]
  linarith only [el,er]

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
