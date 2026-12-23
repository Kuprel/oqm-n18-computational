import N18.Radial.ChartFastLimbs

namespace N18.Radial.Fast


variable (x y : UInt64) (hx : Tiny x) (hy : Tiny y)

theorem assembled :
    x.toNat*y.toNat = 18446744073709551616 * (high x).toNat * (high y).toNat +
      4294967296 * ((high x).toNat * (low y).toNat + (high y).toNat * (low x).toNat) +
      (low x).toNat * (low y).toNat := by
  calc
    _ = ((high x).toNat * 4294967296 + (low x).toNat) *
          ((high y).toNat * 4294967296 + (low y).toNat) :=
      congrArg₂ Nat.mul (halves x).symm (halves y).symm
    _ = _ := by ring

include hx hy in
theorem parts :
    x.toNat*y.toNat = 18446744073709551616 * (leading x y).toNat +
      4294967296 * (middle x y).toNat + (low (trailing x y)).toNat := by
  rw [assembled,leading_eq x y hx hy,middle_eq x y hx hy, mul_assoc]
  have u := halves (trailing x y)
  rw [trailing_eq] at u
  omega

def Short (x y : UInt64) := (leading x y).toNat < 549755813888

theorem quotient_eq (h : Short x y) :
    (quotient x y).toNat = (leading x y).toNat * 8388608 + (middle x y).toNat / 512 ∧
    (quotient x y).toNat < 9223372036854775806 := by
  have a : (8388608:UInt64).toNat = 8388608 := rfl
  have b : (512:UInt64).toNat = 512 := rfl
  have u := (middle x y).toNat_lt
  unfold Short at h
  have v := mult (leading x y) 8388608 (by rw [a];omega)
  have w := UInt64.toNat_div (middle x y) 512
  rw [b] at w
  rw [a] at v
  rw [quotient,plus _ _ (by omega),v,w]
  omega

theorem exact_eq : exactBit x y = true ↔ (middle x y).toNat % 512 = 0 ∧
    (low (trailing x y)).toNat = 0 := by
  simp only [exactBit,Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj,UInt64.toNat_mod]
  rfl

include hx hy in
theorem product_quotient (h : Short x y) :
    x.toNat * y.toNat / 2199023255552 = (quotient x y).toNat ∧
    (exactBit x y = true ↔ x.toNat * y.toNat % 2199023255552 = 0) := by
  have u := parts x y hx hy
  have v := low_lt (trailing x y)
  rw [exact_eq,(quotient_eq x y h).1]
  omega

end N18.Radial.Fast
