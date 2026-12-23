import N18.Majority.Lighting

/-! # A bound at a bias, tilt, latitude and longitude vertex -/
noncomputable section
namespace N18.Majority
open Harmonic (H U M Tilt Beam Ray Dir coord u_pos h_pos m_pos sg quoteAt demand
  tiltX tiltY Law)
open Fence (dil)

def amountFor (s : Bool) (b : Beam) (r : Ray) :=
  (reply b r).cost.toNat + if s then 0 else 2*(b.l+1)

def payFor (s : Bool) (m : Model) (t : Tilt) (z : Band) (r : Ray) :=
  (amountFor s (light m t z) r:ℝ)/H

def projection (s t h z y x : ℝ) := t*z + s*h*y*dil*x

variable {m : Model} {t : Tilt} {z : Band} {r : Ray} {x y s : ℝ}

theorem amountFor_le {b : Beam} (hb : b.Valid) (hr : r.Valid) (j : Bool) :
    amountFor j b r ≤ 12*H := by
  have h := reply_le hb hr
  have hl := hb.2.2.2
  unfold amountFor
  unfold H at *
  split <;> omega

theorem at_vertex (hm : m.Sane) (ht : Bounded t) (hz : z.Sane) (hr : r.Valid)
    (hx : |x-r.X| ≤ 1/U) (hs : m.arc.lower ≤ s ∧ s ≤ m.arc.upper)
    (hy : z.y ≤ y ∧ y ≤ z.Y) (j : Bool) :
    demand j dil m.arc.C s (tiltX t) (tiltY t) z.Z y x ≤ payFor j m t z r := by
  let b := light m t z
  have f := light_fits hm ht hz
  have hp : 0 ≤ tiltY t := by unfold tiltY;positivity
  have hq : 0 ≤ z.y := by unfold Band.y coord;positivity
  have hs' : 0 ≤ m.arc.lower := by unfold Law.lower;positivity
  have hd : 0 ≤ dil := by norm_num [dil]
  have lo := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hs.1 hp) hy.1 hq (mul_nonneg (hs'.trans hs.1) hp)) hd) h_pos.le
  have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hs.2 hp) hy.2 (hq.trans hy.1)
      (mul_nonneg ((hs'.trans hs.1).trans hs.2) hp)) hd) h_pos.le
  have w := f.cost hr hx lo hi
  rw [mul_assoc (H:ℝ) _ x,← mul_add,abs_mul,abs_of_pos h_pos] at w
  have k := f.bias.2
  have n := Nat.cast_nonneg (α:=ℝ) (reply b r).cost.toNat
  unfold payFor
  rw [le_div_iff₀' h_pos]
  simp only [demand,quoteAt,sg,mul_add,mul_max_of_nonneg _ _ h_pos.le,amountFor,Nat.cast_add]
  unfold b at n
  cases j <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_mul,Nat.cast_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,← max_add_add_right] <;>
    apply max_le <;> linarith only [k,n,w]

theorem oriented_scaled (s : Bool) (x : ℝ) : oriented s (H*x) = H*oriented s x := by
  cases s <;> simp [oriented]

theorem vertex_branch (hm : m.Sane) (ht : Bounded t) (hz : z.Sane) (hr : r.Valid)
    (hx : |x-r.X| ≤ 1/U) (hh : 128 < (reply (light m t z) r).cost.toNat) :
    ∃ s y, (s=m.arc.lower ∧ y=z.y ∨ s=m.arc.upper ∧ y=z.Y) ∧
      let u := reply (light m t z) r
      (u.cost.toNat:ℝ)/H ≤
        oriented u.plus (projection s (tiltX t) (tiltY t) z.Z y x) - m.arc.C*z.Z + 244/H := by
  have f := light_fits hm ht hz
  have h := f.sign hr hx hh
  rcases h with h|h
  · refine ⟨m.arc.upper,z.Y,Or.inr ⟨rfl,rfl⟩,?_⟩
    dsimp only
    rw [mul_assoc (H:ℝ) _ x,← mul_add,oriented_scaled] at h
    rw [div_le_iff₀' h_pos,mul_add,mul_sub,mul_div_cancel₀ _ h_pos.ne']
    exact h
  · refine ⟨m.arc.lower,z.y,Or.inl ⟨rfl,rfl⟩,?_⟩
    dsimp only
    rw [mul_assoc (H:ℝ) _ x,← mul_add,oriented_scaled] at h
    rw [div_le_iff₀' h_pos,mul_add,mul_sub,mul_div_cancel₀ _ h_pos.ne']
    exact h

#print axioms vertex_branch
end N18.Majority
