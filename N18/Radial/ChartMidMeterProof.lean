import N18.Radial.ChartMidMeter
import N18.Radial.ChartMidClerkSettleProof

namespace N18.Radial.Fast.PriceRows.Meter

open PackedCost (Terms)

structure Represents (x : Amount) (z : ℤ) : Prop where
  lo : x.minor.toNat < 2199023255552
  hi : x.major.toNat < 36028797018963968
  eq : x.value = z

theorem normalize_ok {x : Terms} {n : ℕ} {z : ℤ}
    (h : PackedCost.Good x n z) (ok : x.ok = true) (cap : n ≤ 3) :
    Represents (normalize x) z := by
  obtain ⟨a,b,e⟩ := h ok
  constructor <;>
    simp only [normalize,Amount.value,UInt64.toNat_add,UInt64.toNat_div,UInt64.toNat_mod,
      show (2199023255552:UInt64).toNat = 2199023255552 by rfl] <;> omega

theorem larger_ok {x y : Amount} {a b : ℤ} (h : Represents x a) (g : Represents y b) :
    Represents (larger x y) (max a b) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨g₁,g₂,g₃⟩ := g
  simp only [Amount.value] at h₃ g₃
  rw [larger]
  split_ifs <;> constructor <;>
    simp only [Amount.value,UInt64.lt_iff_toNat_lt] at * <;> omega

theorem add_ok (x : Amount) {y : Amount} {z : ℤ} (h : Represents y z) :
    (add x y).value = x.value+z := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [Amount.value] at h₃
  unfold add
  dsimp only
  split
  · next e =>
    simp only [Total.value,Amount.value,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,
      UInt64.toNat_add,UInt64.toNat_div,UInt64.toNat_mod,
      show (2199023255552:UInt64).toNat = 2199023255552 by rfl] at e ⊢
    omega
  · simp only [Total.value,Amount.value,h₃]

theorem append_ok (z : Total) (x y : Terms) (a b : ℤ)
    (h : PackedCost.Good x 1 a) (g : PackedCost.Good y 3 b)
    (r : Unit → ℤ) (e : r () = max a b) :
    (append z x y r).value = z.value + max a b := by
  rw [append]
  split
  · next ok =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
    have f := larger_ok (normalize_ok h p (by decide)) (normalize_ok g q (by decide))
    cases z with
    | small v => exact add_ok v f
    | wide t => simp only [Total.value,f.eq]
  · exact congrArg (z.value+·) e

end N18.Radial.Fast.PriceRows.Meter
