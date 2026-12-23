import N18.Radial.ChartNorthPlan
import N18.Radial.ChartNorthRectangle
import N18.Radial.ChartFirstEvaluate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Fast Fast.Refine Chart.Lattice First


variable (L : Layout) (F : Fixed.Series.Formula) (S : Fixed.Series.Stride)
    (u : Chart.Series.Cell)

def compute : Base.Data L :=
  let I := Fast.data L F S
  Rectangle.lower (Fast.board L) I (Edges.load (I.sweeps.get 0).source)
    (fun b => Word.encode (Pay.ratio (Fixed.Series.endpoint u.bias b)))
    (fun b => Word.encode (Pay.ratio (Fixed.Series.endpoint u.tilt b)))

theorem merge_ok (X : Fast.Four (Base.Data L)) (p : L.Sites) (a : Bool) :
    Base.read L (Rectangle.merge X) p a =
      bottom (fun j => Base.read L (at4 X j) p a) := by
  simp only [Base.read,Base.entry,Rectangle.merge,keep_ok,save4_ok]
  erw [cache_ok,cache_ok,save4_ok,save2_ok]
  rfl

theorem branch_eq (p : L.Sites) (a : Bool) (j : Box.Pair) :
    Base.read L (evaluate noLoss L F S (Fixed.Series.endpoint u.bias j.1)
      (Fixed.Series.endpoint u.tilt j.2)) p a = branchAt F S L u p a j := by
  rw [evaluate_noLoss _ _ _ _ _ u.pole]
  simp only [atSite,branchAt,Fixed.Series.node,First.point,Fixed.Series.endpoint,
    Bool.false_eq_true,if_false]

theorem compute_ok : Base.read L (compute L F S u) = boxAt F S L u := by
  funext p a
  let f (j : Box.Pair) := evaluate noLoss L F S (Fixed.Series.endpoint u.bias j.1)
    (Fixed.Series.endpoint u.tilt j.2)
  change Base.read L (Rectangle.merge (save4 f)) p a = bottom (branchAt F S L u p a)
  rw [merge_ok,save4_ok]
  exact congrArg bottom (funext (branch_eq L F S u p a))

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
