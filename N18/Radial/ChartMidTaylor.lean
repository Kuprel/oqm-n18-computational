import N18.Radial.ChartMidRule

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
open Real

def rem : ℚ := 1 / 1000000000000000000000

def coeff (u : ℝ) (k : ℕ) := (Complex.I^k).re * u^k / (k.factorial:ℝ)

def taylor (u t : ℝ) := ∑ k : Fin 48, coeff u k.val * t^k.val

theorem remainder (z : ℂ) (h : ‖z‖ ≤ 6) :
    ‖Complex.exp z - ∑ k ∈ Finset.range 48, z^k/k.factorial‖ ≤ (rem:ℝ) := by
  have e : ‖z‖ / (Nat.succ 48:ℝ) ≤ 1/2 := by norm_num; linarith
  refine (Complex.exp_bound' (n:=48) e).trans ?_
  have f : ‖z‖^48 ≤ 6^48 := pow_le_pow_left₀ (norm_nonneg _) h _
  calc
    _ ≤ (6:ℝ)^48 / (Nat.factorial 48:ℝ) * 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right f (by positivity)) (by norm_num)
    _ ≤ _ := by norm_num [rem,Nat.factorial]

theorem real_term (u t : ℝ) (k : ℕ) :
    (((((u*t:ℝ):ℂ)*Complex.I)^k/k.factorial):ℂ).re = coeff u k * t^k := by
  rw [mul_pow,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    Complex.div_ofReal_re,Complex.re_ofReal_mul,mul_pow,coeff]
  ring

theorem taylor_error {u t : ℝ} (h : |u*t| ≤ 6) :
    |cos (u*t)-taylor u t| ≤ (rem:ℝ) := by
  have e : ‖((u*t:ℝ):ℂ)*Complex.I‖ ≤ 6 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact h
  have p := (Complex.abs_re_le_norm _).trans (remainder _ e)
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re,Complex.re_sum] at p
  simp_rw [real_term] at p
  rw [taylor,Fin.sum_univ_eq_sum_range (fun k => coeff u k * t^k)]
  exact p
end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
