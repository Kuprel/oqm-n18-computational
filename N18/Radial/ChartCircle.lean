import N18.Radial.ChartRoot

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle
open Finset

def turn : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => let t := turn n; (-t.2,t.1)

def term (x : ℚ) (n : ℕ) : ℚ × ℚ :=
  let a := x^n/n.factorial
  (a*(turn n).1,a*(turn n).2)

def series (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,0)
  | n+1 =>
    let f := series x n
    let y := term x n
    (f.1+y.1,f.2+y.2)

def asComplex (p : ℚ × ℚ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I

theorem turn_ok (n : ℕ) : asComplex (turn n) = Complex.I ^ n := by
  induction n with
  | zero => simp [asComplex,turn]
  | succ n ih =>
    rw [pow_succ,← ih]
    simp only [turn,asComplex,Rat.cast_neg,add_mul,mul_assoc,Complex.I_mul_I,mul_neg_one]
    ring

theorem term_ok (x : ℚ) (n : ℕ) :
    asComplex (term x n) = ((x:ℂ)*Complex.I)^n/n.factorial := by
  rw [mul_pow,← turn_ok]
  simp only [asComplex,term,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  ring

theorem series_ok (x : ℚ) (n : ℕ) :
    asComplex (series x n) = ∑ k ∈ range n, ((x:ℂ)*Complex.I)^k/k.factorial := by
  induction n with
  | zero => simp [series,asComplex]
  | succ n ih =>
    rw [sum_range_succ,← ih,← term_ok]
    simp only [asComplex,series,Rat.cast_add]
    ring

theorem realPart (p : ℚ × ℚ) : (asComplex p).re = (p.1:ℝ) := by
  simp [asComplex]

theorem imagPart (p : ℚ × ℚ) : (asComplex p).im = (p.2:ℝ) := by
  simp [asComplex]

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball
