import N18.Radial.ChartMidTillRun
import N18.Radial.ChartMidTillZoneProof
import N18.Radial.ChartMidTillInvoiceProof

namespace N18.Radial.Fast.Refine.Latitude.Till

theorem pick_eq (w : Two ℤ) (d : Floor) (q : Panel) (xs : List Note) :
    decode (pick w d q xs) = Tableau.pick w d (panel q) (decode xs) := by
  simp only [decode,pick,List.map_cons,note_eq]
  rfl

theorem cover_eq (n : ℕ) (t : Terrace.Tree) (a : Bool) (q : Panel) (xs : List Note) :
    decode (cover n t a q xs) = Tableau.cover n t a (panel q) (decode xs) := by
  induction n generalizing t q xs with
  | zero => cases t <;> exact pick_eq _ _ _ _
  | succ n ih =>
    cases t with
    | leaf => exact pick_eq _ _ _ _
    | fork =>
      rw [cover,Tableau.cover,cut_eq]
      cases (Plain.raw (panel q)).cut false <;>
        simp only [pick_eq,ih,branch_eq,line_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem collect_eq (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :
    decode (collect T Z H) = Tableau.collect T Z H := by
  unfold collect Tableau.collect
  change _ = Fin.foldl 13 _ (decode [])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,cover_eq,square_eq]

theorem restore (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :
    decode (collect T Z H).reverse = (Tableau.collect T Z H).reverse := by
  rw [← collect_eq,decode,decode,List.map_reverse]

theorem run_eq (D : Board (fun i => r i+1) (c+1)) :
    run (Depot.board (r:=r) (c:=c) D) D = Joint.run (r:=r) (c:=c) D := by
  rw [← Tableau.run_eq]
  funext dy X H depth fuel R M
  unfold run Tableau.run
  dsimp only
  rw [guides_eq,settle_eq,restore]

end N18.Radial.Fast.Refine.Latitude.Till
