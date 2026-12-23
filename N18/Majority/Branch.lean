import N18.Majority.Longitude

/-! # What the signed computation in a single grid entry certifies -/
noncomputable section
namespace N18.Majority
open Harmonic (Beam Ray W H U sg wh wh_nn sg_mul times_precision value value_bound)
open Harmonic.Fast

def reading (b : Beam) (r : Ray) := (value b (point r)).toNat
def reply (b : Beam) (r : Ray) := answer b (point r)
theorem same_reply (b : Beam) (r : Ray) : answer b (mkNode r).pt = reply b r := by
  simp only [answer,mkNode,reply]
  rfl

private theorem high_word {x y : W} (h : y ≤ x) : max x y = x :=
  UInt64.toNat_inj.mp ((UInt64.toNat_max ..).trans (max_eq_left (UInt64.le_iff_toNat_le.mp h)))

private theorem low_word {x y : W} (h : ¬y ≤ x) : max x y = y := by
  rw [UInt64.le_iff_toNat_le] at h
  exact UInt64.toNat_inj.mp ((UInt64.toNat_max ..).trans (max_eq_right (le_of_not_ge h)))

private theorem high_zero (x : W) : max x 0 = x := high_word UInt64.zero_le

theorem answer_eq (b : Beam) (r : Ray) :
    (reply b r).cost = cut (value b (point r)+128) b.l.toUInt64 := by
  unfold reply answer value
  split <;> simp only [high_zero]

variable {b : Beam} {r : Ray}

theorem reading_bounds (hb : b.Valid) (hr : r.Valid) :
    reading b r ≤ 4*H ∧ b.top r.X ≤ (reading b r:ℝ)+1 := value_bound hb hr

theorem reply_eq (hb : b.Valid) (hr : r.Valid) :
    (reply b r).cost.toNat = reading b r + 128 - b.l := by
  have hl := hb.2.2.2
  have ha := (reading_bounds hb hr).1
  rw [answer_eq,cut_nat,word_eq (hl.trans_lt (by decide)),add_eq]
  · rfl
  · change reading b r + 128 < 2^64
    unfold H at ha
    omega

theorem reply_le (hb : b.Valid) (hr : r.Valid) :
    (reply b r).cost.toNat ≤ 5*H := by
  rw [reply_eq hb hr]
  have ha := (reading_bounds hb hr).1
  unfold H at *
  omega

theorem cast_diff (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast h)

theorem lower_reply (hb : b.Valid) (hr : r.Valid) :
    b.top r.X + 127 - b.l ≤ ((reply b r).cost.toNat:ℝ) := by
  rw [reply_eq hb hr]
  refine le_trans ?_ (cast_diff _ _)
  push_cast
  linarith only [(reading_bounds hb hr).2]

theorem upper_reply (hb : b.Valid) (hr : r.Valid)
    (h : 128 < (reply b r).cost.toNat) :
    0 < reading b r ∧ ((reply b r).cost.toNat:ℝ) = (reading b r:ℝ)+128-b.l := by
  rw [reply_eq hb hr] at h ⊢
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

def oriented (s : Bool) (x : ℝ) := if s then x else -x

theorem diff_le {x y : ℕ} (h : 0 < x-y) : ((x-y:ℕ):ℝ) = (x:ℝ)-y :=
  Nat.cast_sub (by omega)

theorem chosen (hb : b.Valid) (hr : r.Valid) (hp : 0 < reading b r) :
    (reading b r:ℝ) ≤ oriented (reply b r).plus ((b.a:ℝ)+b.b*r.X)+1 ∨
    (reading b r:ℝ) ≤ oriented (reply b r).plus ((b.a:ℝ)+b.c*r.X)+1 := by
  obtain ⟨ha,hb',hc,_⟩ := hb
  obtain ⟨hp',hx⟩ := sg_mul r hr
  obtain ⟨h₁,h₂,h₃⟩ := times_precision hb' hp'
  obtain ⟨_,h₄,h₅⟩ := times_precision (hc.trans hb') hp'
  have hw := word_eq (ha.trans_lt (by decide : 2*H < 2^64))
  simp only [reply,reading,value,answer,hx,sg,oriented,decide_eq_true_eq] at hp ⊢
  split
  · rename_i e
    simp only [e,↓reduceIte] at hp
    split
    · rename_i hh
      rw [high_word hh,cut_nat,hw] at hp ⊢
      right
      rw [diff_le hp]
      linarith only [h₅]
    · rename_i hh
      rw [low_word hh,cut_nat,hw] at hp ⊢
      left
      rw [diff_le hp]
      linarith only [h₂]
  · left
    simp only [UInt64.zero_le,↓reduceIte]
    rw [add_eq (by rw [hw];unfold H at ha h₁; omega),hw,Nat.cast_add]
    linarith only [h₂]

#print axioms chosen
end N18.Majority
