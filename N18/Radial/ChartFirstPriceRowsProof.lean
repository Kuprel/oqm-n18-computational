import N18.Radial.ChartFirstPriceRows
import N18.Radial.ChartFirstShortGroup

namespace N18.Radial.Fast.PriceRows

open Refine

variable {n : ℕ}

theorem dot_eq (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → ℤ) :
    dot (row v) (((table P).blocks.get k).get j) = PackedCost.six P k j v := by
  simp only [dot,row,table,cache_ok,pack,allowed,rem,PackedCost.six,PackedCost.merge,
    PackedCost.term,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem quote_eq (P : Sheet n) (w : Weights) :
    quote (table P) w (row w.low) (row w.high) = PackedCost.price P w := by
  funext k
  simp only [quote,dot_eq,PackedCost.price]
  rfl

theorem numerator_eq (P : Sheet n) (w : Weights) (s : Piece n) :
    numerator (table P) w s = PackedCost.numerator w s P := by
  simp only [numerator,quote_eq,PackedCost.numerator]

theorem cost_eq (P : Sheet n) : cost (table P) = PackedCost.cost P := by
  funext a
  simp only [cost,numerator_eq,PackedCost.cost]

theorem charge_eq (P : Sheet n) : charge (table P) = PackedCost.charge P := by
  funext p
  simp only [charge,numerator_eq,PackedCost.charge]

theorem due_eq (D : Pending n) (V : Sheet n) : due D V = PackedCost.due D V := by
  simp only [due,charge_eq,PackedCost.due]

theorem debit_eq (B : Book n) (V : Sheet n) :
    debit B V = B.entries.foldl (fun s p => s + PackedCost.cost V p) 0 := by
  simp only [debit,cost_eq]

theorem choose_eq (P : Sheet (n+1)) (w : Weights) (m : ℤ) :
    choose (table P) w m = Limb.choose (PackedCost.price P w) m w.weight := by
  simp only [choose,quote_eq]

theorem apply_eq (Q : Bid n) : apply Q (table Q.prior) = PackedCost.apply Q := by
  funext D z m
  simp only [apply,choose_eq,PackedCost.apply]

theorem certify_eq (Q : Bid n) : certify Q (table Q.prior) = PackedCost.certify Q := by
  funext D z m
  simp only [certify,choose_eq,PackedCost.certify]

variable {r : Fin 13 → ℕ} {k : ℕ}

theorem upper_eq (Q : Bid n) (D : Board r k) (X : Field r k) :
    upper Q D X = PackedCost.upper Q D X := by
  rw [upper,apply_eq,PackedCost.upper]

theorem lower_eq (Q : Bid n) (D : Board r k) (X : Field r k) :
    lower Q D X = PackedCost.lower Q D X := by
  rw [lower,certify_eq,PackedCost.lower]

end N18.Radial.Fast.PriceRows
