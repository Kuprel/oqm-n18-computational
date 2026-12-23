import N18.Radial.ChartFastPending
import N18.Radial.ChartInitialPrices

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {n : ℕ} {r : Fin 13 → ℕ} {c : ℕ}

theorem charge_shift (V : Sheet n) (l : List (Payment n)) (a b : ℤ) :
    l.foldl (fun m d => m + Pending.process V d) (a+b) =
      l.foldl (fun m d => m + Pending.process V d) a + b := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih =>
    rw [List.foldl_cons,List.foldl_cons,add_right_comm,ih]

variable (Q : Bid n) (h : Q.upper = true) (V : Sheet (n+1))

include h in
theorem applyTo_ok (P : Pending (n+1)) (z : Site) (m : ℤ) :
    (Q.applyTo P z m).total V = Q.step V (P.total V) z m := by
  simp only [Bid.applyTo,Pending.total,Pending.due,List.foldl_cons,charge_shift,
    Bid.step,Bid.cost,Bid.error,h,if_true,Bid.part]
  rfl

include h in
theorem record_ok (P : Pending (n+1)) (z : Four Site) (m : Four ℤ) :
    (Q.record P z m).total V = Q.cycle V (P.total V) z m := by
  simp only [Bid.record,Bid.cycle,allFour,applyTo_ok Q h]

include h in
theorem collect_ok (D : Board r c) (X : Field r c) :
    (Q.collect D X).total V = Q.tally V D X := by
  let f (d : Pending (n+1)) := d.total V
  have e : Totals.empty (n+1) = f (Pending.empty (n+1)) := rfl
  rw [Bid.collect,Bid.tally,e]
  apply fold_through f
  intro u i
  apply fold_through f
  intro v j
  apply fold_through f
  intro w k
  exact record_ok _ h _ _ _ _

theorem pending_prices (D : Pending n) (M : Market) (V : Sheet n) (q : ℕ) :
    D.prices M q = M.actual (D.total V) q := rfl

end N18.Radial.Fast
