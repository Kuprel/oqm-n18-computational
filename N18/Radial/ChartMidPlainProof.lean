import N18.Radial.ChartMidPlain
import N18.Radial.ChartMidDepotProof

namespace N18.Radial.Fast.Refine.Latitude.Plain

open Porch (Saved Panel)

theorem raw_eq (q : Panel) : raw q = Porch.view q := rfl

theorem middle_eq (p q : Saved) : middle p q = Timber.middle p q := rfl

theorem line_eq (q : Panel) (a : Bool) : line q a = Timber.line q a := by
  cases a <;> rfl

theorem branch_eq (q : Panel) (m : Two Saved) (a b : Bool) :
    branch q m a b = Porch.branch q m a b := by
  cases a <;> cases b <;> rfl

theorem kept_eq (q : Quad) : kept q = save2 q.keep := rfl

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem row_eq (T : Depot.Roots r c) (X : Signed (fun i => r i+1) (c+1)) (i : Fin 13) :
    row T X i = Depot.row T X i := rfl

theorem square_eq (i : Fin 13) {n : ℕ} (A : Cache (n+1) (Cache (c+1) Panel))
    (j : Fin n) (k : Fin c) (g : Pair) :
    square i A j k g = Porch.square i A j k g := rfl

end N18.Radial.Fast.Refine.Latitude.Plain
