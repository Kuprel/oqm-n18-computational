import N18.Radial.ChartMidCircular
import N18.Radial.ChartMidCheby
import N18.Radial.ChartShift

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle

theorem taylor_den (x : ℤ) (n : ℕ) :
    (taylor x n).den = n.factorial * unit^n := by
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    simp only [taylor,Taylor.advance,ih,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,pow_succ]
    ring

theorem taylor_pos (x : ℤ) (n : ℕ) : 0 < (taylor x n).den := by
  rw [taylor_den]
  have := unit_pos
  positivity

theorem taylor_terms (x : ℤ) (n : ℕ) :
    ((taylor x n).nr:ℚ) = x^n * (turn n).1 ∧
    ((taylor x n).ni:ℚ) = x^n * (turn n).2 := by
  induction n with
  | zero => simp [taylor,turn]
  | succ n ih =>
    simp only [taylor,Taylor.advance,turn,Int.cast_mul,Int.cast_neg,ih.1,ih.2,pow_succ]
    constructor <;> ring

theorem taylor_step (x : ℤ) (n : ℕ) :
    ((taylor x n).nr:ℚ) = (term (val x) n).1 * (taylor x n).den ∧
    ((taylor x n).ni:ℚ) = (term (val x) n).2 * (taylor x n).den := by
  have hu : (unit:ℚ) ≠ 0 := by exact_mod_cast unit_pos.ne'
  have hf : (n.factorial:ℚ) ≠ 0 := by positivity
  have e := taylor_terms x n
  simp only [taylor_den,term,val,show N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle.scale = unit from rfl,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow,e.1,e.2,div_pow]
  constructor <;> field_simp

theorem taylor_sum (x : ℤ) (n : ℕ) :
    ((taylor x n).re:ℚ) = (series (val x) n).1 * (taylor x n).den ∧
    ((taylor x n).im:ℚ) = (series (val x) n).2 * (taylor x n).den := by
  induction n with
  | zero => simp [taylor,series]
  | succ n ih =>
    have e := taylor_step x n
    simp only [taylor,Taylor.advance,series,Int.cast_add,Int.cast_mul,ih.1,ih.2,e.1,e.2]
    constructor <;> ring

end
end N18.Radial.MidCalc
