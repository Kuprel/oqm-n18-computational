import N18.Radial.ChartFirstLimb
import N18.Radial.ChartFastShelfProof

namespace N18.Radial.Fast.Limb

theorem small_word {x : ℤ} (h : small x = true) :
    ((word x).toNat : ℤ) = x ∧ Tiny (word x) := by
  have p : 0 ≤ x ∧ x < 4611686018427387904 := of_decide_eq_true h
  have e : (word x).toNat = x.toNat := by
    change x.toNat % 18446744073709551616 = x.toNat
    exact Nat.mod_eq_of_lt (by omega)
  rw [Tiny,e]
  omega

theorem times_eq (x y : ℤ) : times x y = prodUp x y := by
  unfold times
  split
  · rename_i h
    dsimp only
    split
    · rfl
    · rename_i g
      have v := Bool.and_eq_true_iff.mp h
      have u := small_word v.1
      have w := small_word v.2
      have f : rounded (word x) (word y) true ≠ failed := fun e => g (beq_iff_eq.mpr e)
      have a := (rounded_eq _ _ true u.2 w.2 (short_of_rounded _ _ true f)).1
      simp only [if_true,Nat.cast_mul,u.1,w.1] at a
      rw [a]
      rfl
  · rfl

def decode (z : ℤ × ℤ) := z.1 * scale + z.2

theorem remainder (x y : UInt64) :
    (x*y % 2199023255552).toNat = x.toNat*y.toNat % 2199023255552 := by
  rw [UInt64.toNat_mod,UInt64.toNat_mul]
  change x.toNat*y.toNat%18446744073709551616%2199023255552 = _
  omega

theorem pair_eq (x y : ℤ) : decode (pair x y) = x*y := by
  unfold pair
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have u := small_word h.1.1
    have v := small_word h.1.2
    have f : Short (word x) (word y) := h.2
    have e := (product_quotient _ _ u.2 v.2 f).1
    have r : (((word x).toNat * (word y).toNat : ℕ):ℤ) = x*y := by
      rw [Nat.cast_mul,u.1,v.1]
    simp only [decode,remainder,scale]
    omega
  · simp only [decode,scale]
    omega

theorem plus_eq (x y : ℤ × ℤ) : decode (plus x y) = decode x + decode y := by
  simp only [decode,plus,scale]
  omega

theorem ceil_eq (x : ℤ × ℤ) : ceil x = up (decode x) Word.unit := by
  simp only [ceil,decode,scale,up,Word.unit]
  omega

variable {n : ℕ}

theorem six_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) :
    decode (six P k j v) = fold6 (fun i => v i * P.atKey k (j,i)) := by
  simp only [six,plus_eq,pair_eq,fold6]

theorem price_eq (P : Sheet n) (w : Weights) : price P w = w.price P := by
  funext k
  rw [price,ceil_eq,plus_eq,six_eq,six_eq]
  rfl

theorem scatter_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) (m : ℤ) :
    scatter P k j v m = P.scatter k j (fun s => prodUp m (v s)) Fast.order := by
  simp only [scatter,times_eq]
  rfl

theorem deposit_eq (P : Sheet n) (k : Fin n) (w : Weights) (m : ℤ) :
    deposit P k w m = P.deposit k w m := by
  simp only [deposit,Sheet.deposit,scatter_eq]

theorem update_eq (P : Sheet n) (w : Weights) (s : Piece n) :
    update P w s = P.update w s := by
  simp only [update,Sheet.update,deposit_eq]

theorem numerator_eq (w : Weights) (s : Piece n) (V : Sheet n) :
    numerator w s V = w.numerator s V := by
  simp only [numerator,Weights.numerator,price_eq,beq_iff_eq]
  split_ifs <;> simp_all

end N18.Radial.Fast.Limb
