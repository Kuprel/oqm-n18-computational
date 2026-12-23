import N18.Radial.ChartFastBid
import N18.Radial.ChartFastSheetProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {n : ℕ}

def Totals.see (B : Totals n) : Batch.Count n :=
  ⟨B.booked.see,B.spare,B.zero,B.gross,B.errors⟩

def fromQuote (Q : Batch.Quote) : Bid Q.levels :=
  ⟨encodeSheet Q.prior,Word.encode Q.G,Q.upper⟩

theorem search_ok (cost : Fin n → ℤ) (m : ℤ) (fuel : ℕ) (i j : Fin n) :
    search cost m fuel i j = Batch.search cost m fuel i j := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [search,Batch.search]
    split
    · rfl
    · simp only [ih]

theorem choose_ok (cost : Fin (n+1) → ℤ) (m w : ℤ) :
    (choose cost m w).see = Batch.choose cost m w := by
  have h : @search (n+1) cost m = Batch.search cost m := by
    funext a b c
    exact search_ok _ _ _ _ _
  simp only [choose,Batch.choose,h]
  generalize Batch.search cost m 16 0 (Fin.last n) = k
  split <;> rfl


end N18.Radial.Fast
