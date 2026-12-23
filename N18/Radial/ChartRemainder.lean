import N18.Radial.ChartCircle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle

def tolerance : ℚ := 1/1000000000000000000000

def approx (x : ℚ) := series x 40

theorem remainder (z : ℂ) (h : ‖z‖ ≤ 4) :
    ‖Complex.exp z - ∑ k ∈ Finset.range 40, z^k/k.factorial‖ ≤ (tolerance:ℝ) := by
  have e : ‖z‖ / (Nat.succ 40:ℝ) ≤ 1/2 := by norm_num; linarith
  refine (Complex.exp_bound' (n:=40) e).trans ?_
  have f : ‖z‖^40 ≤ 4^40 := pow_le_pow_left₀ (norm_nonneg _) h _
  calc
    _ ≤ (4:ℝ)^40 / (Nat.factorial 40:ℝ) * 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right f (by positivity)) (by norm_num)
    _ ≤ _ := by norm_num [tolerance,Nat.factorial]

theorem complex_ok {x : ℚ} (h : |x| ≤ 4) :
    ‖Complex.exp (((x:ℝ):ℂ)*Complex.I) - asComplex (approx x)‖ ≤ (tolerance:ℝ) := by
  have e : ‖((x:ℝ):ℂ)*Complex.I‖ ≤ 4 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast h
  have a := remainder _ e
  rw [approx,series_ok]
  push_cast at a ⊢
  exact a

theorem cos_ok {x : ℚ} (h : |x| ≤ 4) :
    |Real.cos x - ((approx x).1:ℝ)| ≤ (tolerance:ℝ) := by
  have a := (Complex.abs_re_le_norm _).trans (complex_ok h)
  rwa [Complex.sub_re,Complex.exp_ofReal_mul_I_re,realPart] at a

theorem sin_ok {x : ℚ} (h : |x| ≤ 4) :
    |Real.sin x - ((approx x).2:ℝ)| ≤ (tolerance:ℝ) := by
  have a := (Complex.abs_im_le_norm _).trans (complex_ok h)
  rwa [Complex.sub_im,Complex.exp_ofReal_mul_I_im,imagPart] at a

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball
