import N18.Radial.ChartMidClerk
import N18.Radial.ChartMidVoucherProof
import N18.Radial.ChartFirstRapidGroup

namespace N18.Radial.Fast.PriceRows.Clerk

open Refine.Latitude
variable {n : ℕ}

theorem less_eq (P : Sheet n) (v : Cell) (k : Fin n) (m : ℤ) :
    Bracket.less (table P) v.z.w v.a v.b k m =
      decide (quote (table P) v.z.w v.a v.b k ≤ m) := by
  rw [v.ha,v.hb,Bracket.less_ok,Tender.value_eq]

theorem finish_eq (P : Table n) (v : Cell) (m : ℤ) (i j : Fin n) :
    finish P v m i j = (Limb.split i j (quote P v.z.w v.a v.b i)
      (quote P v.z.w v.a v.b j) m v.z.w.weight).part := by
  simp only [finish,Tender.value_eq]
  by_cases h : quote P v.z.w v.a v.b i ≤ m
  · simp only [h,↓reduceIte]
  · simp only [Limb.split,h,false_and,↓reduceIte,min_self]

theorem search_eq (P : Sheet n) (v : Cell) (m : ℤ) (fuel : ℕ) (i j : Fin n) :
    search (table P) v m fuel i j =
      (Limb.search (quote (table P) v.z.w v.a v.b) m v.z.w.weight fuel i j
        (quote (table P) v.z.w v.a v.b i) (quote (table P) v.z.w v.a v.b j)).part := by
  induction fuel generalizing i j with
  | zero => exact finish_eq _ _ _ _ _
  | succ fuel ih =>
    simp only [search,Limb.search,less_eq,decide_eq_true_eq]
    split
    · exact finish_eq _ _ _ _ _
    · split <;> exact ih _ _

theorem choose_eq (P : Sheet (n+1)) (v : Cell) (m : ℤ) :
    choose (table P) v m =
      (Limb.choose (quote (table P) v.z.w v.a v.b) m v.z.w.weight).part := by
  simp only [choose,Limb.choose,less_eq,decide_eq_true_eq]
  split
  · rfl
  · exact search_eq _ _ _ _ _ _

theorem pay_eq (Q : Bid n) (w : Weights) : pay Q.rebate w = Q.pay w := by
  rw [pay,ShortProduct.Bolt.mul_eq,ShortProduct.mul_eq,Bid.pay]

end N18.Radial.Fast.PriceRows.Clerk
