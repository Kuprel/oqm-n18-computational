import N18.Radial.ChartMidPorch
import N18.Radial.ChartMidTerraceProof

namespace N18.Radial.Fast.Refine.Latitude.Porch

theorem avg_eq : avg = Spot.mean := by
  funext x y
  unfold avg Spot.mean up
  omega

theorem blend_eq (u v : Slot → ℤ) :
    (blend u v).read = fun i => Spot.mean (u i) (v i) := by
  rw [← avg_eq]
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> fin_cases b <;> rfl

theorem midpoint_eq : midpoint = Refine.Eager.midpoint := by
  funext a b
  simp only [midpoint,Refine.Eager.midpoint,Refine.Eager.average,Fast.keep6_ok,blend_eq]

def panel (q : Quad) : Panel := save4 fun i => save (at4 q i)

theorem view_panel (q : Quad) : view (panel q) = q := by rfl

theorem line_eq (q : Quad) (a : Bool) :
    line (panel q) a = save2 fun b => save ((Refine.Eager.midline q a).get b) := by
  simp only [line,panel,Fast.save4_ok,save,midpoint_eq,Refine.Eager.midline,Fast.save2_ok]
  cases a <;> rfl

theorem branch_eq (q : Quad) (a b : Bool) :
    branch (panel q) (line (panel q) a) a b = panel (q.branch (Refine.Eager.midline q a) a b) := by
  rw [line_eq]
  simp only [branch,panel,Quad.branch,Fast.save4_ok,Fast.save2_ok]
  apply congrArg save4
  funext i
  split <;> split <;> rfl

theorem pick_eq (w : Two ℤ) (d : Floor) (q : Quad) (xs : List Express.Asset) :
    pick w d (panel q) xs = Terrace.pick w d q xs := by
  simp only [pick,Terrace.pick,view_panel]
  rfl

theorem cover_eq (n : ℕ) (T : Terrace.Tree) (use : Bool) (q : Quad) (xs : List Express.Asset) :
    cover n T use (panel q) xs = Terrace.cover n T use q xs := by
  induction n generalizing T q xs with
  | zero =>
    cases T <;> rw [cover,Terrace.cover,pick_eq]
  | succ n ih =>
    cases T with
    | leaf => rw [cover,Terrace.cover,pick_eq]
    | fork =>
      rw [cover,Terrace.cover,view_panel]
      cases q.cut false with
      | none => exact pick_eq _ _ _ _
      | some a => simp only [branch_eq,ih]

end N18.Radial.Fast.Refine.Latitude.Porch
