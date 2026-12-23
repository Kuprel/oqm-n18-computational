import N18.Radial.ChartCostTile

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Chart.Lattice
open Mesh (rad)


open Bank
open N18.Interpolation.LabelLaw.Ball.Offers (Patch)


namespace Formula
variable (F : Formula) (S : Stride) (L : Layout) (u : Chart.Series.Cell)

def incBounds (v : L.Cells) (k : Four) :=
  (F.rates v.1 v.2.1.1).bound (nodes L u v k) (S.sizes L v.2.1.1)

def incValues (v : L.Cells) (k : Four) :=
  (F.rates v.1 v.2.1.1).val (nodes L u v k)

variable {F S u} {q : Ball.Data} {d : ℚ} {ps : List Patch} (v : L.Cells)
    (b : F.Holds u q d ps) (w : S.Holds u)

include b w

theorem Holds.incValues (k : Four) :
    (F.incValues L u v k).Holds ((Patchwork.I L u v d ps).val (Box.vertex k)) :=
  (b.rates v.1 v.2.1.1).val (node_ok L u w.hu v k)

theorem Holds.incBounds (k : Four) :
    (F.incBounds S L u v k).Contains (Patchwork.I L u v d ps) :=
  (b.rates v.1 v.2.1.1).bound (node_ok L u w.hu v k) (w.sizes L v)
    ((zone L.grid u v).narrow w.hb) (vertex_mem k)

end Formula
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
