import N18.Radial.ChartFirstCutSites
import N18.Radial.ChartFirstCutBatch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Slices
open Fast Fast.Refine Chart.Lattice

variable (L : Layout) (F : Fixed.Series.Formula) (S : Fixed.Series.Stride)
    (u : Chart.Series.Cell) (piece den : ℕ)

def assembled (D : Board (numRows L) (numCols L)) (I : Input) : Base.Data L :=
  let J := Edges.load (I.sweeps.get 0).source
  let f := Panel.line D I J (Panel.ends Anisotropic.code u.bias)
  Cuts.combine piece den (f (Anisotropic.code u.tilt.1)) (f (Anisotropic.code u.tilt.2))

theorem merge_ok (X : Fast.Four (Base.Data L)) (p : L.Sites) (a : Bool) :
    Base.read L (Cuts.merge piece den X) p a =
      Cuts.floorAt piece den (fun j => Base.read L (at4 X j) p a) := by
  simp only [Base.read,Base.entry,Cuts.merge,keep_ok,save4_ok]
  erw [cache_ok,cache_ok,save4_ok,save2_ok]

theorem assembled_ok :
    Base.read L (assembled L u piece den (Fast.board L) (Fast.data L F S)) =
      values piece den F S L u := by
  funext p a
  simp only [assembled,Cuts.combine,merge_ok,save4_ok,values]
  apply congrArg (Cuts.floorAt piece den)
  funext j
  rcases j with ⟨b,t⟩
  cases t <;> simp only [if_true,Bool.false_eq_true,if_false,Panel.line,save2_ok,
    ShortProduct.Sparse.field_eq]
  · exact North.branch_eq L F S u p a (b,false)
  · exact North.branch_eq L F S u p a (b,true)

end Chart.First.Slices
end
end N18.Interpolation.LabelLaw.Ball
