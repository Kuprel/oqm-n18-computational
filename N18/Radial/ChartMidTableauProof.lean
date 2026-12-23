import N18.Radial.ChartMidTableau
import N18.Radial.ChartMidReceiptPadProof
import N18.Radial.ChartMidPlainProof

namespace N18.Radial.Fast.Refine.Latitude.Tableau

theorem pick_eq : pick = Counter.pick := by
  funext w d q B
  rfl

theorem cover_eq : cover = Counter.cover := by
  funext n t a q xs
  induction n generalizing t q xs with
  | zero => cases t <;> rfl
  | succ n ih =>
    cases t with
    | leaf => rfl
    | fork =>
      rw [cover,Counter.cover]
      rw [Plain.raw_eq]
      cases (Porch.view q).cut false <;> simp only [Plain.line_eq,Plain.branch_eq,pick_eq,ih]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem collect_eq : collect (r:=r) (c:=c) = Counter.collect := by
  funext T Z H
  simp only [collect,Counter.collect,cover_eq,Plain.square_eq,Plain.row_eq]

theorem run_eq (D : Board (fun i => r i+1) (c+1)) :
    run (Depot.board (r:=r) (c:=c) D) D = Joint.run (r:=r) (c:=c) D := by
  rw [← Counter.run_eq]
  funext dy X H depth fuel R M
  unfold run Counter.run
  rw [collect_eq]

end N18.Radial.Fast.Refine.Latitude.Tableau
