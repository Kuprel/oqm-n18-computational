import N18.Radial.ChartFirstPayRows
import N18.Radial.ChartFirstPriceRowsProof

namespace N18.Radial.Fast.PriceRows.Direct

open Refine

variable {n : ℕ}

theorem roundedUp_eq {x y : ℤ} (a : PackedCost.fits x = true) (b : PackedCost.fits y = true) :
    roundedUp (Limb.word x) (Limb.word y) = PackedCost.times x y := by
  simp only [PackedCost.times,PackedCost.term,a,b,Bool.and_self,if_true]
  rfl

theorem scatter_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) (m : ℤ) :
    scatter P k j v (row v) m = PackedCost.scatter P k j v m := by
  unfold scatter
  split
  · rename_i h
    simp only [row,pack,allowed,Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨a,b,c⟩,d,e,f⟩,u⟩
    simp only [row,pack,roundedUp_eq u a,roundedUp_eq u b,roundedUp_eq u c,
      roundedUp_eq u d,roundedUp_eq u e,roundedUp_eq u f]
    rfl
  · rfl

theorem deposit_eq (P : Sheet n) (k : Fin n) (w : Weights) (m : ℤ) :
    deposit P k w (row w.low) (row w.high) m = PackedCost.deposit P k w m := by
  simp only [deposit,PackedCost.deposit,scatter_eq]

theorem update_eq (P : Sheet n) (w : Weights) (s : Piece n) :
    update P w (row w.low) (row w.high) s = PackedCost.update P w s := by
  simp only [update,PackedCost.update,deposit_eq]

theorem partial_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) :
    partialCost (row v) (((table P).blocks.get k).get j) =
      Quick.six (Quick.guide P) k j (Quick.row v) := by
  simp only [partialCost,row,table,cache_ok,pack,Quick.six,Quick.row,Quick.Guide.get,
    Quick.guide,Dense.within,Array.getElem_map,Nat.add_assoc,Limb.word,Quick.word]

theorem guess_eq (P : Sheet n) (i j : Fin 22) (u v : Slot → ℤ) (k : Fin n) :
    guess (table P) i j (row u) (row v) k =
      Quick.quote (Quick.guide P) i j (Quick.row u) (Quick.row v) k := by
  simp only [guess,Quick.quote,partial_eq]

theorem search_eq (P : Sheet n) (i j : Fin 22) (u v : Slot → ℤ) (m w : ℤ)
    (target : UInt64) (fuel : ℕ) (a b : Fin n) (x y : UInt64) :
    search (table P) i j (row u) (row v) m w target fuel a b x y =
      Quick.search (Quick.guide P) i j (Quick.row u) (Quick.row v) m w target fuel a b x y := by
  induction fuel generalizing a b x y with
  | zero => rfl
  | succ fuel ih => simp only [search,Quick.search,guess_eq,ih]

theorem offer_eq (P : Sheet (n+1)) (w : Weights) (m : ℤ) :
    offer (table P) w (row w.low) (row w.high) m = Quick.offer (Quick.guide P) w m := by
  simp only [offer,Quick.offer,guess_eq,search_eq]

theorem assign_eq (P : Sheet (n+1)) :
    assign (table P) = PackedCost.assign (Quick.guide P) := by
  funext B w m
  simp only [assign,PackedCost.assign,offer_eq,update_eq]

end N18.Radial.Fast.PriceRows.Direct
