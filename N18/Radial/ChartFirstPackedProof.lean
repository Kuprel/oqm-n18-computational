import N18.Radial.ChartFirstPacked
import N18.Radial.ChartFirstFixedProof

namespace N18.Radial.Fast.PackedCost

def Good (v : Terms) (n : ℕ) (z : ℤ) :=
  v.ok = true →
    v.major.toNat < n * 9007199254740992 ∧
    v.minor.toNat < n * 2199023255552 ∧
    z = (v.major.toNat:ℤ)*2199023255552 + v.minor.toNat

theorem bounded {x : ℤ} (h : fits x = true) :
    ((Limb.word x).toNat:ℤ) = x ∧ Tiny (Limb.word x) ∧
      (Limb.word x).toNat ≤ 140737488355327 ∧ (high (Limb.word x)).toNat ≤ 32767 := by
  have t : 0 ≤ x ∧ x < 140737488355328 := of_decide_eq_true h
  have u := Limb.small_word (x:=x) (decide_eq_true (by omega))
  rw [high_eq]
  exact ⟨u.1,u.2,by omega,by omega⟩

theorem term_ok (x y : ℤ) : Good (term x y) 1 (x*y) := by
  intro h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx,tx,vx,bx⟩ := bounded a
  obtain ⟨hy,ty,vy,by'⟩ := bounded b
  have sm : Short (Limb.word x) (Limb.word y) := by
    rw [Short,leading_eq _ _ tx ty]
    have e := Nat.mul_le_mul bx by'
    omega
  have he : (((Limb.word x).toNat*(Limb.word y).toNat:ℕ):ℤ) = x*y := by
    rw [Nat.cast_mul,hx,hy]
  have hm := Nat.mul_le_mul vx vy
  have hq := (product_quotient _ _ tx ty sm).1
  simp only [term,Limb.remainder]
  omega

theorem merge_ok {x y : Terms} {n m : ℕ} {a b : ℤ}
    (h : Good x n a) (k : Good y m b) (cap : n+m ≤ 12) : Good (merge x y) (n+m) (a+b) := by
  intro u
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp u
  have e := h v
  have f := k w
  simp only [merge,UInt64.toNat_add]
  omega

theorem finish_ok {x : Terms} {n : ℕ} {z : ℤ} (h : Good x n z)
    (a : x.ok = true) (cap : n ≤ 12) : finish x = up z Word.unit := by
  have e := h a
  rw [finish,UInt64.toNat_add,UInt64.toNat_div,UInt64.toNat_add]
  change (((x.major.toNat+((x.minor.toNat+2199023255551)%18446744073709551616)/
    2199023255552)%18446744073709551616:ℕ):ℤ) = -((-z)/2199023255552)
  omega

theorem times_eq (x y : ℤ) : times x y = prodUp x y := by
  unfold times
  dsimp only
  split
  · exact finish_ok (term_ok _ _) (by assumption) (by decide)
  · rfl

variable {n : ℕ}

theorem six_ok (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) :
    Good (six P k j v) 6 (fold6 (fun i => v i * P.atKey k (j,i))) := by
  let t (i : Slot) := term_ok (v i) (P.atKey k (j,i))
  have h (b : Bool) := merge_ok (t (b,0))
    (merge_ok (t (b,1)) (t (b,2)) (by decide)) (by decide)
  have v := merge_ok (h true) (h false) (by decide)
  exact v

theorem price_eq (P : Sheet n) (w : Weights) : price P w = w.price P := by
  funext k
  unfold price
  dsimp only
  split
  · exact finish_ok (merge_ok (six_ok P k w.first w.low) (six_ok P k w.second w.high)
      (by decide)) (by assumption) (by decide)
  · rfl

end N18.Radial.Fast.PackedCost
