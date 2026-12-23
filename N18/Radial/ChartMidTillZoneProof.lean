import N18.Radial.ChartMidTillZone
import N18.Radial.ChartMidTillProof

namespace N18.Radial.Fast.Refine.Latitude.Till

def side (x : Two Corner) : Two Porch.Saved := ⟨x.t.view,x.f.view⟩
def panel (q : Panel) : Porch.Panel := ⟨side q.t,side q.f⟩

theorem scores_eq (q : Panel) (s : Bool) : scores q s = (Plain.raw (panel q)).scores s := by
  cases s <;> rfl

theorem first_index (p : Corner) : p.view.point.data.first = p.w.first := by
  simp only [Corner.view,weight]
  split <;> rfl

theorem cut_eq (q : Panel) : cut q = (Plain.raw (panel q)).cut false := by
  rw [cut,Quad.cut,scores_eq,scores_eq]
  have e : ((Plain.raw (panel q)).corner false false).data.first = q.f.f.w.first :=
    first_index q.f.f
  rw [e]

theorem line_eq (q : Panel) (a : Bool) :
    side (line q a) = Plain.line (panel q) a := by
  cases a <;> simp only [line,Plain.line,panel,side,middle_eq,Bool.false_eq_true,↓reduceIte]

theorem branch_eq (q : Panel) (m : Two Corner) (a b : Bool) :
    panel (branch q m a b) = Plain.branch (panel q) (side m) a b := by
  cases a <;> cases b <;> rfl

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem at_row (T : Depot.Roots r c) (X : Signed (fun i => r i+1) (c+1)) (i : Fin 13)
    (j : Fin (r i+1)) (k : Fin (c+1)) (g : Pair) :
    (at4 (((row T X i).get j).get k) g).view =
      at4 (((Plain.row T X i).get j).get k) g := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> simp only [row,Plain.row,cache_ok,at4,Two.get,put_eq,
    Bool.false_eq_true,↓reduceIte]

theorem square_eq (T : Depot.Roots r c) (X : Signed (fun i => r i+1) (c+1)) (i : Fin 13)
    (j : Fin (r i)) (k : Fin c) (g : Pair) :
    panel (square i (row T X i) j k g) = Plain.square i (Plain.row T X i) j k g := by
  simp only [square,Plain.square]
  split <;> simp only [panel,side,lift_eq,at_row]

end N18.Radial.Fast.Refine.Latitude.Till
