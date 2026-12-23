import N18.Radial.ChartFastField
import N18.Radial.ChartFastBoardProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


theorem fold_through {A B : Type} (f : A → B) {n : ℕ}
    (a : A → Fin n → A) (b : B → Fin n → B) (u : A)
    (h : ∀ x i, f (a x i) = b (f x) i) :
    f (Fin.foldl n a u) = Fin.foldl n b (f u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ,Fin.foldl_succ,ih _ (fun x i => b x i.succ) _ (fun x i => h x i.succ),h]

theorem four_through {A B : Type} (f : A → B)
    (a : A → Pair → A) (b : B → Pair → B) (u : A)
    (h : ∀ x i, f (a x i) = b (f x) i) :
    f (allFour a u) = Batch.pairs b (f u) := by
  simp only [allFour,Batch.pairs,h]

variable (L : Lattice.Layout) (Q : Batch.Quote)
  (X : Field (numRows L) (numCols L)) (m : L.Sites → ℤ)

def Represents :=
  ∀ i j k g, at4 (((X.get i).get j).get k) g = m (point L i j k g)

theorem tally_ok (h : Represents L X m) :
    ((fromQuote Q).tally (encodeSheet Q.prices) (board L) X).see = Q.count L m := by
  rw [Batch.Quote.count,Batch.walk,Bid.tally]
  apply fold_through
  intro u i
  apply fold_through
  intro v j
  apply fold_through
  intro b k
  rw [Bid.cycle]
  apply four_through
  intro t g
  rw [board_site,h i j k g,step_ok _ _ _ _ _ (site_ok _ _ _),weights_atom]
  rfl

end N18.Radial.Fast
