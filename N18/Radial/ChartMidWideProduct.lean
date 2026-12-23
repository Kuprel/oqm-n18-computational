import N18.Radial.ChartMidFixed
import N18.Radial.ChartFastProduct

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


theorem high57_eq {x y : UInt64}
    (hx : x.toNat < 576460752303423488) (hy : y.toNat < 576460752303423488) :
    (high57 x y).toNat = x.toNat*y.toNat / 144115188075855872 := by
  have tx : Tiny x := by unfold Tiny; omega
  have ty : Tiny y := by unfold Tiny; omega
  have p := parts x y tx ty
  have h := (middle x y).toNat_lt
  have l := low_lt (trailing x y)
  have e : (leading x y).toNat ≤ 134217727 * 134217727 := by
    rw [leading_eq x y tx ty,high_eq,high_eq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have a : (128:UInt64).toNat = 128 := rfl
  have b : (33554432:UInt64).toNat = 33554432 := rfl
  have g := mult (leading x y) 128 (by rw [a]; omega)
  have v := UInt64.toNat_div (middle x y) 33554432
  rw [a] at g
  rw [b] at v
  rw [high57,plus _ _ (by omega),g,v]
  omega

theorem nat_product {a b : ℕ}
    (ha : a < 576460752303423488) (hb : b < 576460752303423488) :
    (high57 a.toUInt64 b.toUInt64).toNat = a*b/144115188075855872 := by
  have p : a.toUInt64.toNat = a := by
    change a % 18446744073709551616 = a
    exact Nat.mod_eq_of_lt (by omega)
  have q : b.toUInt64.toNat = b := by
    change b % 18446744073709551616 = b
    exact Nat.mod_eq_of_lt (by omega)
  rw [high57_eq (by omega) (by omega),p,q]

end
end N18.Radial.MidCalc
