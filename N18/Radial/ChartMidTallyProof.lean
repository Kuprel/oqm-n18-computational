import N18.Radial.ChartMidTally
import N18.Radial.ChartMidChunkProof

namespace N18.Radial.Fast.Refine.Latitude.Chunks

open Express
variable {n : ℕ}

theorem view_zero : (Ledger.zero n).view = Sheet.zero n := expand_zero

theorem view_deposit (s : Ledger n) (k : Fin n) (w : Weights) (a b : PriceRows.Block) :
    (deposit s k w a b).view = Posting.deposit s.view k w a b := by
  cases s with
  | plain p => rfl
  | grid p =>
    simp only [deposit,Posting.deposit,Desk.packed]
    split
    · rfl
    · split
      · rename_i h
        simp only [h,if_true,Ledger.view,expand_scatter]
      · rename_i h
        simp only [h,Bool.false_eq_true,if_false,Ledger.view]

theorem commuting {α β γ : Type} (view : α → β) (f : α → γ → α) (g : β → γ → β)
    (step : ∀ a x, view (f a x) = g (view a) x) (xs : List γ) (a : α) :
    view (xs.foldl f a) = xs.foldl g (view a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih,step]

theorem debit_eq (xs : List Asset) :
    debit xs = xs.foldl Express.enter Roll.start := by
  have step : ∀ a x, Live.view (enter a x) = Express.enter (Live.view a) x := by
    intros
    simp only [Live.view,enter,Express.enter,view_deposit]
  rw [debit,commuting _ _ _ step]
  simp only [Live.view,view_zero,Roll.start]

theorem credit_eq (xs : List Asset) (v : Sheet (n+1)) :
    credit xs v = xs.foldl (Express.issue (PriceRows.table v)) ⟨Sheet.zero _,[]⟩ := by
  let t := PriceRows.table v
  have step : ∀ a x, Bills.view (issue t a x) = Express.issue t (Bills.view a) x := by
    intros
    simp only [Bills.view,issue,Express.issue,view_deposit]
  rw [credit,commuting _ _ _ step]
  simp only [Bills.view,view_zero,t]

theorem release_eq (xs : Solve.Active) (v : Sheet 1) :
    release xs v = xs.foldl (Solve.remove (PriceRows.table v)) (Sheet.zero 1,#[]) := by
  let t := PriceRows.table v
  let showMass : Live → Sheet 1 × Solve.Active := fun s => (s.1.view,s.2)
  have step : ∀ a x, showMass (move t a x) = Solve.remove t (showMass a) x := by
    intros
    simp only [showMass,move,Solve.remove]
    split
    · simp only [view_deposit]
    · rfl
  change showMass (xs.foldl (move t) _) = _
  rw [← Array.foldl_toList,← Array.foldl_toList,commuting _ _ _ step]
  simp only [showMass,view_zero,t]

end N18.Radial.Fast.Refine.Latitude.Chunks
