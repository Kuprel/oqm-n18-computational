import N18.Radial.ChartMidClasp
import N18.Radial.ChartMidCounterProof

namespace N18.Radial.Fast.Refine.Latitude.Counter

open Porch (Saved Panel)

def decode (xs : List Slip) := xs.map view

theorem add (xs : List Slip) (p : Saved) (w m : ℤ) :
    decode (push xs p w m) = Porch.push (decode xs) p w m := rfl

theorem leaf (w : Two ℤ) (d : Floor) (q : Panel) (xs : List Slip) :
    decode (pick w d q xs) = Porch.pick w d q (decode xs) := by
  simp only [Porch.pick,pick,add]

theorem node (n : ℕ) (t : Terrace.Tree) (a : Bool) (q : Panel) (xs : List Slip) :
    decode (cover n t a q xs) = Timber.cover n t a q (decode xs) := by
  induction n generalizing t q xs with
  | zero => cases t <;> exact leaf _ _ _ _
  | succ n ih =>
    cases t with
    | leaf => exact leaf _ _ _ _
    | fork =>
      rw [Timber.cover,cover]
      cases (Porch.view q).cut false <;> simp only [leaf,ih]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem collect_eq (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :
    decode (collect T Z H) = Depot.collect T Z H := by
  unfold collect Depot.collect
  change _ = Fin.foldl 13 _ (decode [])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,node]

end N18.Radial.Fast.Refine.Latitude.Counter
