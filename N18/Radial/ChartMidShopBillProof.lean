import N18.Radial.ChartMidShop
import N18.Radial.ChartLatitudeRetailProof

namespace N18.Radial.Fast.ShortProduct.Shop

open Refine
set_option maxHeartbeats 1000000

theorem edges (s : Bool) (x : Word) (h : Bolt.nearby x = true) :
    (low s x).toInt = Charges.lower s x ∧ (high s x).toInt = Charges.upper s x ∧
      |(low s x).toInt| ≤ 281474976710656 := by
  obtain ⟨_,a,b,_⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans h)
  have e := (light_neg (small_light a)).1
  have f := (light_neg (small_light b)).1
  simp only [Bolt.nearby,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  unfold Small at a b
  cases s <;> simp [low,high,Charges.upper,Charges.lower,Word.a,Word.b,Word.read,h.1.1.1,e,f,a,b]

theorem active_ok (s : Bool) (x : Retail.Piece) (i : Pair)
    (g : Bolt.nearby x.value = true) (e : Bolt.nearby (at4 x.diag i) = true) :
    (active s x.value (at4 x.diag i)).toInt = Retail.active s x i ∧
      |Retail.active s x i| ≤ 281474976710656 := by
  obtain ⟨l,u,_⟩ := edges s _ g
  obtain ⟨d,_,h⟩ := edges s _ e
  rw [d,abs_le] at h
  simp only [active,Retail.active,Int64.lt_iff_toInt_lt,show zero.toInt = 0 by rfl,l,u]
  split_ifs <;> simp only [Word.i64_min,show zero.toInt = 0 by rfl,d,abs_le] <;> repeat' first | exact h | constructor | omega

theorem bill_eq (s : Bool) (x y : Retail.Piece) (i : Pair)
    (gx : Bolt.nearby x.value = true) (gy : Bolt.nearby y.value = true)
    (hx : Bolt.nearby (at4 x.diag i) = true) (hy : Bolt.nearby (at4 y.diag i) = true) :
    ((bill s x.value y.value (at4 x.diag i) (at4 y.diag i)).toNat:ℤ) =
      max 0 (-(Retail.active s x i + Retail.active s y i)) ∧
    (bill s x.value y.value (at4 x.diag i) (at4 y.diag i)).toNat ≤ 562949953421312 := by
  obtain ⟨a,b⟩ := active_ok s x i gx hx
  obtain ⟨c,d⟩ := active_ok s y i gy hy
  rw [abs_le] at b d
  have t : (active s x.value (at4 x.diag i) + active s y.value (at4 y.diag i)).toInt =
      Retail.active s x i + Retail.active s y i := by
    rw [Int64.toInt_add,a,c,Int.bmod_eq_of_le (by omega) (by omega)]
  rw [bill,Diagonal.pos_eq,neg_eq _ (by omega),t]
  omega

end N18.Radial.Fast.ShortProduct.Shop
