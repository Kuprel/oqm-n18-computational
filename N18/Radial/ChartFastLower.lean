import N18.Radial.ChartFastSign

namespace N18.Radial.Fast


variable {x y : Int64} (hx : Word.light x = true) (hy : Word.light y = true)

theorem below_zero (x : Int64) : x < 0 ↔ x.toInt < 0 := Int64.lt_iff_toInt_lt

theorem abs_val (x : Int64) (h : 0 ≤ x.toInt) : (x.toUInt64.toNat : ℤ) = x.toInt := by
  have a : 0 ≤ x := Int64.le_iff_toInt_le.mpr h
  rw [Int64.toNat_toUInt64_of_le a,Int64.cast_toNatClampNeg _ a]

theorem light_iff : Word.light x = true ↔
    -4611686018427387904 < x.toInt ∧ x.toInt < 4611686018427387904 := by
  simp only [Word.light,Bool.and_eq_true,decide_eq_true_eq,Int64.lt_iff_toInt_lt]
  rfl

include hx in
theorem light_neg : (-x).toInt = -x.toInt ∧ Word.light (-x) = true := by
  have b := light_iff.mp hx
  rw [light_iff,neg_eq x (by omega)]
  omega

include hx in
theorem magnitude :
    ((absWord x).toNat:ℤ) = |x.toInt| ∧ Tiny (absWord x) := by
  have b := light_iff.mp hx
  have a : ((absWord x).toNat:ℤ) = |x.toInt| := by
    simp only [absWord,below_zero]
    split
    · rename_i h
      rw [abs_of_neg h,abs_val _ (by rw [(light_neg hx).1];omega),(light_neg hx).1]
    · rename_i h
      rw [abs_of_nonneg (by omega),abs_val _ (by omega)]
  refine ⟨a,?_⟩
  unfold Tiny
  rw [abs_eq_max_neg] at a
  omega

include hx in
theorem abs_neg_same : absWord (-x) = absWord x := by
  apply UInt64.toNat_inj.mp
  have a := (magnitude hx).1
  have b := (magnitude (light_neg hx).2).1
  rw [(light_neg hx).1, abs_neg] at b
  omega

include hx hy in
theorem signed_eq :
    (if (decide (x < 0) != decide (y < 0)) then
      -(((absWord x).toNat*(absWord y).toNat:ℕ):ℤ) else
       (((absWord x).toNat*(absWord y).toNat:ℕ):ℤ)) = x.toInt*y.toInt := by
  simp only [below_zero, Nat.cast_mul, (magnitude hx).1, (magnitude hy).1]
  by_cases a : x.toInt < 0 <;> by_cases b : y.toInt < 0
  · simp [a,b,abs_of_neg]
  · simp [a,b,abs_of_neg,abs_of_nonneg (not_lt.mp b)]
  · simp [a,b,abs_of_neg,abs_of_nonneg (not_lt.mp a)]
  · simp [a,b,abs_of_nonneg (not_lt.mp a), abs_of_nonneg (not_lt.mp b)]

include hx hy in
theorem lower_eq (h : Short (absWord x) (absWord y)) :
    (lower x y).toInt = x.toInt*y.toInt / 2199023255552 ∧
      -9223372036854775808 < (lower x y).toInt := by
  rw [lower, ← signed_eq hx hy]
  exact rounded_eq _ _ _ (magnitude hx).2 (magnitude hy).2 h

end N18.Radial.Fast
