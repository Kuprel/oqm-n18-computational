import N18.Radial.ChartBatchPlan
import N18.Radial.ChartFastBase

namespace N18.Radial.Fast

variable (x y : UInt64)

def Tiny (x : UInt64) := x.toNat < 4611686018427387904

theorem high_eq : (high x).toNat = x.toNat / 4294967296 := by
  rw [high, UInt64.toNat_div]
  rfl

theorem low_eq : (low x).toNat = x.toNat % 4294967296 := by
  rw [low, UInt64.toNat_mod]
  rfl

theorem high_lt (hx : Tiny x) : (high x).toNat ≤ 1073741823 := by
  rw [high_eq]
  unfold Tiny at hx
  omega

theorem low_lt : (low x).toNat ≤ 4294967295 := by
  rw [low_eq]
  omega

theorem halves :
    (high x).toNat * 4294967296 + (low x).toNat = x.toNat := by
  rw [low_eq,high_eq]
  omega

theorem mult (h : x.toNat*y.toNat < 18446744073709551616) :
    (x*y).toNat = x.toNat*y.toNat := by
  rw [UInt64.toNat_mul,Nat.mod_eq_of_lt h]

theorem plus (h : x.toNat+y.toNat < 18446744073709551616) :
    (x+y).toNat = x.toNat+y.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt h]

theorem leading_eq (hx : Tiny x) (hy : Tiny y) :
    (leading x y).toNat = (high x).toNat * (high y).toNat := by
  have h := Nat.mul_le_mul (high_lt x hx) (high_lt y hy)
  apply mult
  omega

theorem trailing_eq :
    (trailing x y).toNat = (low x).toNat * (low y).toNat := by
  apply mult
  have h := Nat.mul_le_mul (low_lt x) (low_lt y)
  omega

theorem mid_part (hx : Tiny x) :
    (high x*low y).toNat = (high x).toNat*(low y).toNat ∧
    (high x*low y).toNat ≤ 4611686018427387904 := by
  have h := Nat.mul_le_mul (high_lt x hx) (low_lt y)
  rw [mult _ _ (by omega)]
  omega

theorem middle_eq (hx : Tiny x) (hy : Tiny y) :
    (middle x y).toNat = (high (trailing x y)).toNat +
      (high x).toNat*(low y).toNat + (high y).toNat*(low x).toNat := by
  have a := mid_part x y hx
  have b := mid_part y x hy
  have t : (high (trailing x y)).toNat ≤ 4294967295 := by
    rw [high_eq]
    have := (trailing x y).toNat_lt
    omega
  have u := plus (high (trailing x y)) (high x*low y) (by omega)
  rw [middle,plus _ _ (by omega),u,a.1,b.1]

end N18.Radial.Fast
