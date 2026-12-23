import N18.Radial.ChartFirstFixedAngle
import N18.Radial.ChartFastLatitudes

namespace N18.Radial.Fast.FixedAngle

open N18.Interpolation.LabelLaw.Ball.Chart

private theorem step (x : ℚ) (n : ℕ) :
    Fixed.Circle.term x (n+1) =
    (-(Fixed.Circle.term x n).2*x/(n+1),(Fixed.Circle.term x n).1*x/(n+1)) := by
  simp only [Fixed.Circle.term,Fixed.Circle.turn,pow_succ,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Prod.mk.injEq,div_eq_mul_inv,mul_inv_rev]
  constructor <;> ring

theorem pos (a : ℤ) (n : ℕ) : 0 < (series a n).den := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [series]
    exact Nat.mul_pos ih (Nat.mul_pos (Nat.succ_pos n) (by decide))

private theorem value (a : ℤ) : Fixed.Circle.val a = (a:ℚ)/unit := by
  simp only [Fixed.Circle.val,Fixed.Circle.scale,unit]
  norm_num

theorem series_ok (a : ℤ) (n : ℕ) :
    let z := series a n
    let t := Fixed.Circle.term (Fixed.Circle.val a) n
    let s := Fixed.Circle.series (Fixed.Circle.val a) n
    (z.re:ℚ) = s.1*z.den ∧ (z.im:ℚ) = s.2*z.den ∧
      (z.x:ℚ) = t.1*z.den ∧ (z.y:ℚ) = t.2*z.den := by
  induction n with
  | zero => norm_num [series,Fixed.Circle.term,Fixed.Circle.turn,Fixed.Circle.series]
  | succ n ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨r,i,u,v⟩
    simp only [series,Fixed.Circle.series,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,step,r,i,u,v]
    have h : (unit:ℚ) ≠ 0 := by norm_num [unit]
    refine ⟨by ring,by ring,?_,?_⟩ <;> rw [value] <;> field_simp

private theorem rounded {u : ℤ} {n : ℕ} {x : ℚ} (h : (u:ℚ) = x*n) (hn : 0 < n) :
    u * (unit:ℤ) / n = Fixed.Circle.round x := by
  have g : (↑(u * (unit:ℤ)):ℚ) / n = x*Fixed.Circle.scale := by
    have z : (unit:ℚ) = Fixed.Circle.scale := by norm_num [unit,Fixed.Circle.scale]
    rw [Int.cast_mul,Int.cast_natCast,h,z]
    field_simp
  rw [Fixed.Circle.round,← g,Rat.floor_intCast_div_natCast]

theorem corners_eq (a : ℤ) :
    corners a =
      (Fixed.Circle.round (Fixed.Circle.approx (Fixed.Circle.val a)).2,
       Fixed.Circle.round (Fixed.Circle.approx (Fixed.Circle.val a)).1) := by
  obtain ⟨r,i,_⟩ := series_ok a 40
  exact Prod.ext (rounded i (pos a 40)) (rounded r (pos a 40))

def sc (a : ℤ) : Fixed.Interval × Fixed.Interval :=
  let p := corners a
  ((Fixed.Interval.pad p.1 6).intersect ⟨0,Fixed.unit⟩,
    (Fixed.Interval.pad p.2 6).intersect ⟨-Fixed.unit,Fixed.unit⟩)

theorem sc_eq (a : ℤ) : sc a = Fixed.Circle.sc a := by
  simp only [sc,Fixed.Circle.sc,corners_eq]

end N18.Radial.Fast.FixedAngle
