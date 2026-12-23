import N18.Radial.ChartMidGlen
import N18.Radial.ChartMidPithProof

namespace N18.Radial.Fast.Refine.Latitude.Glen

open Till (Panel Note)
open Forest (Trees)

theorem pick_eq : pick = Vault.pick := by
  funext w d q a b B
  simp only [pick,Vault.pick,Pith.bill_eq]

theorem cover_eq (n : ℕ) (t : Terrace.Tree) (d : Floor) (q : Panel) (xs : Array Note) :
    cover n t d q xs = Forest.cover n t d q xs := by
  induction n generalizing t d q xs with
  | zero => cases t <;> simp only [cover,Forest.cover,pick_eq]
  | succ n ih =>
    cases t with
    | leaf => simp only [cover,Forest.cover,pick_eq]
    | fork =>
      rw [cover,Forest.cover]
      dsimp only
      simp only [Pith.axis_eq,Pith.line_eq,pick_eq,ih]
      cases Signal.axis q (Signal.neg q false) (Signal.neg q true) <;> rfl

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem collect_eq (T : Depot.Roots r c) (F : Trees r) (Z : Test r c) (H : Cache 13 Word) :
    collect T F Z H = Forest.collect T F Z H := by
  simp only [collect,Forest.collect,cover_eq]

theorem run_eq (T : Depot.Roots r c) (F : Trees r) :
    run T F = Forest.run T F := by
  funext D dy X H n fuel R M
  unfold run Forest.run
  dsimp only
  rw [collect_eq]

end N18.Radial.Fast.Refine.Latitude.Glen
