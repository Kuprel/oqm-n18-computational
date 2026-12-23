import N18.Radial.ChartMidClerkSettle
import N18.Radial.ChartMidClerkCashProof

namespace N18.Radial.Fast.PriceRows.Clerk

variable {r : Fin 13 → ℕ} {k n : ℕ}

/-- The view of a folded ledger only needs to be expanded at the end. -/
theorem folded {m : ℕ} (f : Account n → Fin m → Account n)
    (g : Pending n → Fin m → Pending n) (a : Account n)
    (e : ∀ x i, (f x i).view = g x.view i) :
    (Fin.foldl m f a).view = Fin.foldl m g a.view := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ,Fin.foldl_succ,← e]
    exact ih _ _ _ (fun x i => e x i.succ)

theorem upper_eq (Q : Bid n) (D : Board r k) (X : Field r k) :
    (upper Q (prepare D) X).view = Direct.upper Q D X := by
  rw [upper,Direct.upper,walk,Limb.walk,← blank_eq]
  refine folded _ _ _ ?_
  intro a i
  refine folded _ _ _ ?_
  intro b j
  refine folded _ _ _ ?_
  intro c t
  simp only [prepare,keep_ok,cache_ok,allFour,enter_eq]
  rfl

theorem settle_eq (D : Board r k) (X : Field r k) (M : Market) (q : ℕ)
    (z : Word) (P : Sheet (n+1)) (fits : ℤ → Bool) :
    settle (prepare D) X M q z P fits = Rapid.settle D X M q z P fits := by
  simp only [settle,Rapid.settle,← upper_eq,due_eq]
  rfl

end N18.Radial.Fast.PriceRows.Clerk
