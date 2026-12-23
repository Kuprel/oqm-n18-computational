import N18.Radial.ChartMidDispatchPatchSites

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Slices.Patch

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Fast Fast.Refine Chart.Lattice

variable (L : Layout) (F : Fixed.Series.Formula) (S : Fixed.Series.Stride)
    (u : Chart.Series.Cell) (K : Cut)

def assembled (D : Board (numRows L) (numCols L)) (I : Input) : Base.Data L :=
  let J := Edges.load (I.sweeps.get 0).source
  let f := Panel.line D I J (Panel.ends Anisotropic.code u.bias)
  Turn.segmentC K.j K.n K.k K.m (f (Anisotropic.code u.tilt.1)) (f (Anisotropic.code u.tilt.2))

theorem chord_ok (X Y : Base.Data L) (j n : ℕ) (p : L.Sites) (a : Bool) :
    Base.read L (Turn.chord j n X Y) p a =
      Turn.segment j n (Base.read L X p a) (Base.read L Y p a) := by
  simp only [Base.read,Base.entry,Turn.chord,keep_ok]
  erw [cache_ok,cache_ok,save4_ok]
  cases a <;> rfl

theorem assembled_ok :
    Base.read L (assembled L u K (Fast.board L) (Fast.data L F S)) =
      values K F S L u := by
  funext p a
  have e (b t : Bool) := North.branch_eq L F S u p a (b,t)
  simp only [assembled,Turn.segmentC,chord_ok,values,floorAt,Panel.line,
    ShortProduct.Sparse.field_eq]
  rw [← e false false,← e true false,← e false true,← e true true]
  rfl

end Chart.First.Slices.Patch
end
end N18.Interpolation.LabelLaw.Ball
