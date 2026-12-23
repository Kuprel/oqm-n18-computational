import N18.Harmonic.Machine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Scaling and one-sided rounding
The columns giving lower bounds are safe even if an unsigned intermediate
wraps. For the target density we check the stronger bounds which exclude
wraparound and compute the exact floor.
-/
namespace N18.Harmonic
namespace Fast

@[simp] theorem m_nat : m.toNat = M := by decide
@[simp] theorem d_nat : d.toNat = H := by decide

@[simp] theorem word_nat (x : ℕ) : x.toUInt64.toNat = x % 2^64 := by rfl
theorem word_le (x : ℕ) : x.toUInt64.toNat ≤ x := by rw [word_nat]; exact Nat.mod_le _ _
theorem word_eq {x : ℕ} (h : x < 2^64) : x.toUInt64.toNat = x := by
  rw [word_nat, Nat.mod_eq_of_lt h]
theorem add_le (a b : W) : (a+b).toNat ≤ a.toNat+b.toNat :=
  (UInt64.toNat_add a b).le.trans (Nat.mod_le _ _)
theorem mul_le (a b : W) : (a*b).toNat ≤ a.toNat*b.toNat :=
  (UInt64.toNat_mul a b).le.trans (Nat.mod_le _ _)
theorem add_eq {a b : W} (h : a.toNat+b.toNat < 2^64) : (a+b).toNat = a.toNat+b.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt h]

private theorem split_product (a b : ℕ) :
    a*(b/M) + a/M*(b%M) + (a%M)*(b%M)/M = a*b/M := by
  have h : a*b = M*(a*(b/M)+a/M*(b%M)) + (a%M)*(b%M) := by
    calc
      a*b = a*(M*(b/M)+b%M) := by rw [Nat.div_add_mod]
      _ = M*(a*(b/M)) + (M*(a/M) + a%M)*(b%M) := by rw [Nat.div_add_mod a M]; ring
      _ = _ := by ring
  rw [h, Nat.mul_add_div (by decide : M > 0)]

theorem times_floor_le (a b : W) : (times a b).toNat ≤ a.toNat*b.toNat/H := by
  rw [show H = M * M from rfl, ← Nat.div_div_eq_div_mul, ← split_product]
  unfold times
  rw [UInt64.toNat_div, m_nat]
  refine Nat.div_le_div_right ((add_le _ _).trans (Nat.add_le_add
    ((add_le _ _).trans (Nat.add_le_add ((mul_le _ _).trans ?_) ((mul_le _ _).trans ?_))) ?_))
  · rw [UInt64.toNat_div,m_nat]
  · rw [UInt64.toNat_div,UInt64.toNat_mod,m_nat]
  · rw [UInt64.toNat_div,m_nat]
    apply Nat.div_le_div_right
    exact (mul_le _ _).trans (by rw [UInt64.toNat_mod,UInt64.toNat_mod,m_nat])

theorem times_le (a b : W) : (times a b).toNat * H ≤ a.toNat*b.toNat :=
  (Nat.le_div_iff_mul_le (by decide : H > 0)).mp (times_floor_le a b)

theorem times_exact {a b : W} (ha : a.toNat ≤ 2*H) (hb : b.toNat ≤ 2*H) :
    (times a b).toNat = a.toNat*b.toNat/H := by
  rw [show H = M * M from rfl, ← Nat.div_div_eq_div_mul, ← split_product]
  unfold times
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, m_nat]
  have h1 := Nat.mul_le_mul ha (show b.toNat/M ≤ 2*M by unfold H at hb; unfold M; omega)
  have h2 := Nat.mul_le_mul (show a.toNat/M ≤ 2*M by unfold H at ha; unfold M; omega)
    (Nat.mod_lt b.toNat (by decide : M > 0)).le
  have h3 := Nat.mul_le_mul (Nat.mod_lt a.toNat (by decide : M > 0)).le
    (Nat.mod_lt b.toNat (by decide : M > 0)).le
  unfold H M at *
  omega

theorem ratio_le (a b : W) : (ratio a b).toNat * b.toNat ≤ a.toNat*H := by
  let x := (a*m).toNat
  let y := b.toNat
  have h₁ : (ratio a b).toNat ≤ x/y*M + x%y*M/y := by
    unfold ratio
    refine (add_le _ _).trans (Nat.add_le_add ((mul_le _ _).trans ?_) ?_)
    · rw [UInt64.toNat_div,m_nat]
    · rw [UInt64.toNat_div]
      apply Nat.div_le_div_right
      exact (mul_le _ _).trans (by rw [UInt64.toNat_mod,m_nat])
  calc
    _ ≤ (x/y*M + x%y*M/y) * y := Nat.mul_le_mul_right _ h₁
    _ ≤ x/y*M*y + x%y*M := by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
    _ = (y*(x/y)+x%y)*M := by ring
    _ = x*M := by rw [Nat.div_add_mod]
    _ ≤ a.toNat*M*M := Nat.mul_le_mul_right _ ((mul_le _ _).trans (by rw [m_nat]))
    _ = a.toNat*H := by rw [Nat.mul_assoc]; rfl

@[simp] theorem cut_nat (a b : W) : (cut a b).toNat = a.toNat - b.toNat := by
  unfold cut
  split
  · exact UInt64.toNat_sub_of_le _ _ ‹_›
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    exact (Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)).symm
end Fast
end N18.Harmonic
