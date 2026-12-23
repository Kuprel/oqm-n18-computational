import N18.Radial.ChartMidStamp
import N18.Radial.ChartMidClerkSettleProof
import N18.Radial.ChartMidCounterProof

namespace N18.Radial.Fast.PriceRows.Stamp

open Refine.Latitude
open Chunks (Ledger)
open Clerk (Cell Account Register)
variable {r : Fin 13 → ℕ} {k n : ℕ}

theorem pay_eq (z : Word) (w : Weights) : pay z w = Clerk.pay z w := by
  rw [pay]
  split
  · next e =>
    rw [Clerk.pay,ShortProduct.Bolt.mul_eq,ShortProduct.mul_eq,Word.prod,e,Bool.or_true,if_pos rfl]
    rfl
  · rfl

theorem deposit_eq (p : Ledger n) (i : Fin n) (v : Cell) (m : ℤ) :
    deposit p i v m = Clerk.deposit p i v m := by
  cases p with
  | plain => rfl
  | grid =>
    rw [deposit]
    split
    · next e => simp only [Clerk.deposit,Chunks.deposit,e,↓reduceIte]
    · next e =>
      split
      · next h => simp only [Clerk.deposit,Chunks.deposit,Desk.packed,e,h,↓reduceIte,Counter.scatter_eq]
      · rfl

theorem update_eq (p : Ledger n) (v : Cell) (s : Piece n) :
    update p v s = Clerk.update p v s := by
  simp only [update,Clerk.update,deposit_eq]

theorem under_eq (P : Table n) (v : Cell) (m : ℤ)
    (h : (v.a.valid && v.b.valid && PackedCost.fits m) = true) (k : Fin n) :
    under P v m (Limb.word m * 128) k = Bracket.less P v.z.w v.a v.b k m := by
  simp only [Bool.and_eq_true] at h
  simp only [under,Bracket.less,h.1.1,h.1.2,h.2,Bool.true_and,Bool.and_true]

theorem search_eq (P : Table n) (v : Cell) (m : ℤ)
    (h : (v.a.valid && v.b.valid && PackedCost.fits m) = true)
    (fuel : ℕ) (i j : Fin n) : search P v m (Limb.word m * 128) fuel i j =
      Clerk.search P v m fuel i j := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ fuel ih => simp only [search,Clerk.search,under_eq _ _ _ h,ih]

theorem choose_eq (P : Table (n+1)) (v : Cell) (m : ℤ) :
    choose P v m = Clerk.choose P v m := by
  rw [choose]
  split
  · next h => simp only [under_eq _ _ _ h,search_eq _ _ _ h,Clerk.choose]
  · rfl

theorem enter_eq (Q : Bid n) (P : Table (n+1)) (D : Account (n+1)) (v : Cell) (m : ℤ) :
    enter Q P D v m = Clerk.enter Q P D v m := by
  simp only [enter,Clerk.enter,pay_eq,choose_eq,update_eq]

theorem upper_eq (Q : Bid n) (D : Register r k) (X : Field r k) :
    upper Q D X = Clerk.upper Q D X := by
  simp only [upper,Clerk.upper,walk,Clerk.walk,each,enter_eq]
  rfl

theorem settle_eq (D : Board r k) (X : Field r k) (M : Market) (q : ℕ)
    (z : Word) (P : Sheet (n+1)) (fits : ℤ → Bool) :
    settle (Clerk.prepare D) X M q z P fits = Rapid.settle D X M q z P fits := by
  simp only [settle,← Clerk.settle_eq,Clerk.settle,upper_eq]

end N18.Radial.Fast.PriceRows.Stamp
