import N18.Radial.ChartMidBarter
import N18.Radial.ChartMidBazaarProof

namespace N18.Radial.Fast.Refine.Latitude.Barter

variable {n : ℕ}

theorem dot_eq (D : Sheet n) (k : Fin n) (xs : Bazaar.Strip) :
    dot D k (compact xs) = Bazaar.dot (D.atKey k) xs := by
  unfold dot compact Bazaar.dot
  rw [← Array.foldl_toList,List.toList_toArray,List.foldl_map]
  apply congrArg (fun f => xs.foldl f 0)
  funext t x
  change (if D.atKey k x.2 = 0 then t else t + x.1 * D.atKey k x.2) = t + x.1 * D.atKey k x.2
  split
  · next h => rw [h,mul_zero,add_zero]
  · rfl

theorem price_eq (M : Market) (z : Sheet 1) (D : Sheet n) (k : Fin n) (i : Axis) :
    price (prepare M) z D k i = M.price z (D.atKey k) i := by
  rw [← Bazaar.fee_eq]
  simp only [price,Bazaar.fee,prepare,Bazaar.prepare,cache_ok,dot_eq]

theorem charge_eq (M : Market) (z D : Sheet 1) :
    charge (prepare M) z D = Solve.ask M z D := by
  simp only [charge,Solve.ask,funext (price_eq M z D 0)]

theorem fold_zero (n : ℕ) : Fin.foldl n (fun z _ => z) (0 : ℤ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.foldl_succ]; exact ih

theorem first (D : Sheet n) (k : Fin n) (h : ¬0 < k.val) (a : Axis) :
    (D.accumulate false).atKey k a = 0 := by
  rw [Sheet.accumulate,Sheet.atKey_ok]
  have q (j : Fin n) : ¬ j < k := by omega
  simp only [q,Bool.false_eq_true,and_false,or_false,↓reduceIte,add_zero,fold_zero]

theorem earlier_eq (M : Market) (z : Sheet 1) (D : Sheet n) (k : Fin n) (i : Axis) :
    earlier z (Sheet.tabulate (price (prepare M) z (D.accumulate true))) k i =
      M.price z ((D.accumulate false).atKey k) i := by
  rw [earlier]
  split
  · next h => rw [Sheet.atKey_ok,price_eq,Bazaar.previous D k h]
  · next h =>
    have nil : Market.sumRow (fun _ => 0) = 0 := by
      simp only [Market.sumRow,fold6,add_zero,fold_zero]
    simp only [Market.price,first D k h,mul_zero,nil,show up 0 scale57 = 0 by rfl,add_zero]

theorem actual_eq (M : Market) (D : Totals n) (q : ℕ) :
    actual (prepare M) M D q = M.actual D q := by
  simp only [actual,Market.actual,earlier_eq,Sheet.atKey_ok,price_eq]

end N18.Radial.Fast.Refine.Latitude.Barter
