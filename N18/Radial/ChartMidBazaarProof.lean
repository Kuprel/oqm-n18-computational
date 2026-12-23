import N18.Radial.ChartMidBazaar
import N18.Radial.ChartFastFieldProof
import N18.Radial.ChartFastMarketProof

namespace N18.Radial.Fast.Refine.Latitude.Bazaar

theorem dot_from (u : Axis → ℤ) (xs : Strip) (a : ℤ) :
    xs.foldl (fun s p => s + p.1 * u p.2) a = a + dot u xs := by
  unfold dot
  induction xs generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,zero_add]
    rw [ih (a + _),ih (p.1 * _),add_assoc]

theorem dot_add (k u : Axis → ℤ) (j : Fin 22) (s : Slot) (xs : Strip) :
    dot u (add k j s xs) = k (j,s) * u (j,s) + dot u xs := by
  by_cases h : k (j,s) = 0
  · simp [add,h]
  · simp only [add,h,↓reduceIte]
    unfold dot
    simp only [List.foldl_cons,zero_add]
    exact dot_from u xs _

theorem stripe_ok (k u : Axis → ℤ) (j : Fin 22) (xs : Strip) :
    dot u (stripe k j xs) = dot u xs + fold6 (fun s => k (j,s) * u (j,s)) := by
  simp only [stripe,order,List.foldr_cons,List.foldr_nil,dot_add,fold6]
  ac_rfl

theorem before (k u : Axis → ℤ) :
    dot u (row k).1 = Market.sumRow (fun j => (if j.1.val < 9 then k j else 0)*u j) := by
  let step := fun (x : ℤ) (j : Fin 22) =>
    x + fold6 (fun s => (if j.val < 9 then k (j,s) else 0) * u (j,s))
  change (fun x : Row => dot u x.1) (Fin.foldl 22 (extend k) ([],[])) =
    Fin.foldl 22 step (dot u [])
  refine fold_through (fun x : Row => dot u x.1) (extend k) step ([],[]) ?_
  intro x j
  by_cases h : j.val < 9
  · simp only [extend,h,↓reduceIte,stripe_ok,step]
  · simp [extend,h,step,fold6]

theorem after (k u : Axis → ℤ) :
    dot u (row k).2 = Market.sumRow (fun j => (if j.1.val < 9 then 0 else k j)*u j) := by
  let step := fun (x : ℤ) (j : Fin 22) =>
    x + fold6 (fun s => (if j.val < 9 then 0 else k (j,s)) * u (j,s))
  change (fun x : Row => dot u x.2) (Fin.foldl 22 (extend k) ([],[])) =
    Fin.foldl 22 step (dot u [])
  refine fold_through (fun x : Row => dot u x.2) (extend k) step ([],[]) ?_
  intro x j
  by_cases h : j.val < 9
  · simp [extend,h,step,fold6]
  · simp only [extend,h,↓reduceIte,stripe_ok,step]

theorem fee_eq (M : Market) (z : Sheet 1) (u : Axis → ℤ) (i : Axis) :
    fee (prepare M) z u i = M.price z u i := by
  simp only [fee,prepare,cache_ok,before,after,Market.price,Market.key]

theorem charge_eq (M : Market) (z D : Sheet 1) :
    charge (prepare M) z D = Solve.ask M z D := by
  simp only [charge,Solve.ask,funext (fee_eq M z (D.atKey 0))]

variable {n : ℕ}

theorem previous (D : Sheet n) (k : Fin n) (h : 0 < k.val) :
    (D.accumulate true).atKey ⟨k.val-1,by omega⟩ = (D.accumulate false).atKey k := by
  funext a
  simp only [Sheet.accumulate,Sheet.atKey_ok]
  apply congrArg (fun f => Fin.foldl n f 0)
  funext z j
  have e : (j < (⟨k.val-1,by omega⟩ : Fin n) ∨
      (j = (⟨k.val-1,by omega⟩ : Fin n) ∧ True)) ↔
      (j < k ∨ (j = k ∧ false = true)) := by
    simp only [Fin.lt_def,Fin.ext_iff,and_true,Bool.false_eq_true,and_false,or_false]
    omega
  rw [if_congr e rfl rfl]

theorem left_eq (M : Market) (z : Sheet 1) (D : Sheet n) (k : Fin n) :
    left (prepare M) z (D.accumulate false)
      (Sheet.tabulate fun l => fee (prepare M) z ((D.accumulate true).atKey l)) k =
      M.price z ((D.accumulate false).atKey k) := by
  funext i
  unfold left
  split
  · next h => rw [Sheet.atKey_ok,previous D k h,fee_eq]
  · exact fee_eq ..

theorem actual_eq (M : Market) (D : Totals n) (q : ℕ) :
    actual (prepare M) M D q = M.actual D q := by
  simp only [actual,Market.actual,left_eq,Sheet.atKey_ok,fee_eq]

end N18.Radial.Fast.Refine.Latitude.Bazaar
