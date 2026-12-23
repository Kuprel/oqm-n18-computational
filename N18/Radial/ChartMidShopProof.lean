import N18.Radial.ChartMidShopBillProof

namespace N18.Radial.Fast.ShortProduct.Shop

open Refine
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem fee_eq (s : Bool) (x y : Retail.Piece)
    (hx : narrow x = true) (hy : narrow y = true) :
    ((fee s x y).toNat:ℤ) =
      up (sum4 fun i => max 0 (-(Retail.active s x i + Retail.active s y i))) 8 ∧
    (fee s x y).toNat ≤ 281474976710656 := by
  simp only [narrow,Diagonal.narrow,Bool.and_eq_true] at hx hy
  have b := bill_eq s x y
  have x0 := b (false,false) hx.1.1 hy.1.1 hx.2.1.1 hy.2.1.1
  have x1 := b (false,true) hx.1.1 hy.1.1 hx.2.1.2 hy.2.1.2
  have x2 := b (true,false) hx.1.1 hy.1.1 hx.2.2.1 hy.2.2.1
  have x3 := b (true,true) hx.1.1 hy.1.1 hx.2.2.2 hy.2.2.2
  simp only [at4,Two.get,Bool.false_eq_true,↓reduceIte] at x0 x1 x2 x3
  simp only [fee,UInt64.toNat_div,UInt64.toNat_add,
    show (7:UInt64).toNat = 7 by rfl,show (8:UInt64).toNat = 8 by rfl,up,sum4]
  omega

theorem price_eq (s : Bool) (x y : Retail.Piece)
    (hx : narrow x = true) (hy : narrow y = true) : price s x y = Retail.price s x y := by
  obtain ⟨e,f⟩ := fee_eq s x y hx hy
  simp only [narrow,Bool.and_eq_true] at hx hy
  obtain ⟨a,b⟩ := Diagonal.part_eq s _ hx.1.2
  obtain ⟨c,d⟩ := Diagonal.part_eq s _ hy.1.2
  simp only [price,UInt64.toNat_add,Retail.price]
  omega

theorem both_eq (x y : Retail.Piece) :
    both x y = ⟨Retail.price true x y,Retail.price false x y⟩ := by
  rw [both]
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := h
    rw [price_eq _ _ _ a b,price_eq _ _ _ a b]
  · rfl

end N18.Radial.Fast.ShortProduct.Shop
