import N18.Radial.ChartFastProduct

namespace N18.Radial.Fast


theorem int_of_u64 (x : UInt64) (h : x.toNat < 9223372036854775808) :
    x.toInt64.toInt = x.toNat := by
  change x.toBitVec.toInt = (x.toBitVec.toNat : ℤ)
  change x.toBitVec.toNat < 9223372036854775808 at h
  exact BitVec.toInt_eq_toNat_of_lt (by omega)

theorem neg_eq (x : Int64) (h : -9223372036854775808 < x.toInt) :
    (-x).toInt = -x.toInt := by
  have a := x.toInt_lt
  rw [Int64.toInt_neg,Int.bmod_eq_of_le (by omega) (by omega)]

theorem failed_val : failed.toInt = 9223372036854775807 := by decide

variable (x y : UInt64) (s : Bool)

theorem short_of_rounded (h : rounded x y s ≠ failed) : Short x y := by
  by_contra H
  have u : (549755813888:UInt64) ≤ leading x y := by
    change 549755813888 ≤ (leading x y).toNat
    unfold Short at H
    omega
  simp [rounded,u] at h

theorem rounded_eq (hx : Tiny x) (hy : Tiny y) (h : Short x y) :
    (rounded x y s).toInt =
      (if s then -((x.toNat*y.toNat:ℕ):ℤ) else ((x.toNat*y.toNat:ℕ):ℤ)) / 2199023255552 ∧
      -9223372036854775808 < (rounded x y s).toInt := by
  have a : ¬ ((549755813888:UInt64) ≤ leading x y) := by
    change ¬ 549755813888 ≤ (leading x y).toNat
    exact Nat.not_le.mpr h
  have b := (quotient_eq x y h).2
  obtain ⟨u,v⟩ := product_quotient x y hx hy h
  have t := int_of_u64 (quotient x y) (by omega)
  rw [rounded]
  simp only [a,if_false]
  cases s
  · simp only [Bool.false_eq_true,if_false,t]
    omega
  · simp only [if_true]
    by_cases z : exactBit x y = true
    · have j := v.mp z
      rw [if_pos z,neg_eq _ (by rw [t];omega),t]
      omega
    · have j := mt v.mpr z
      have k := plus (quotient x y) 1 (by change _ + 1 < _; omega)
      change _ = _ + 1 at k
      have l := int_of_u64 (quotient x y + 1) (by omega)
      rw [if_neg z,neg_eq _ (by rw [l];omega),l]
      omega

end N18.Radial.Fast
