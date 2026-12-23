import N18.Harmonic.Polygon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.List.GetD

/-!
# Integer cosine bounds for every longitude

The real part of the 48-term exponential sum is evaluated at a rational
angle. All comparisons with the recorded integers use a common denominator.
-/
noncomputable section
namespace N18.Harmonic.Angle
open Real Finset

def series (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, (-1:ℝ)^j * x^(2*j) / (2*j).factorial

open Complex in
theorem series_eq (n : ℕ) (x : ℝ) :
    (∑ j ∈ range (2*n), (x*I : ℂ)^j / (j.factorial:ℂ)).re = series n x := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,Complex.add_re,Complex.add_re,ih,
      pow_succ (x*I:ℂ),mul_pow,pow_mul I,Complex.I_sq,series,series,sum_range_succ]
    rw [show (-1:ℂ) = ((-1:ℝ):ℂ) by simp,← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.div_natCast_re,Complex.div_natCast_re]
    rw [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.I_re,Complex.ofReal_im]
    ring

theorem series_bound {x : ℝ} (h : |x| ≤ 7) :
    |cos x - series 24 x| ≤ 1/100000000000000000000 := by
  have a : ‖(x*Complex.I:ℂ)‖ = |x| := by simp
  have b : ‖(x*Complex.I:ℂ)‖ / (Nat.succ 48:ℕ) ≤ 1/2 := by
    rw [a]
    norm_num
    linarith only [h]
  have k := (Complex.abs_re_le_norm _).trans (Complex.exp_bound' b)
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re,series_eq 24 x,a] at k
  refine k.trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg x) h 48) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [Nat.factorial]


end N18.Harmonic.Angle
