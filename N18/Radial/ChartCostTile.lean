import N18.Radial.ChartCostNode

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

def over (j : Pair) (p : L.Sites) :=
  F.upper (node L u j p) (S.sizes L p.2.1.1) p.1

def under (δ : Pair → ℤ) (j : Pair) (p : L.Sites) :=
  F.lower (node L u j p) (S.sizes L p.2.1.1) p.1 p.2.1.1 (δ p.1)

def nodes (v : L.Cells) (k : Four) :=
  node L u k.1 (L.location v k.2.1 k.2.2)

def bounds (v : L.Cells) (k : Four) :=
  F.bounded (nodes L u v k) (S.sizes L v.2.1.1) v.1

def values (v : L.Cells) (k : Four) :=
  F.value (nodes L u v k) v.1

variable {F S u} {q : Ball.Data} {d : ℚ} {ps : List Patch} (v : L.Cells)
    (b : F.Holds u q d ps) (w : S.Holds u)

include b w

theorem Holds.values (k : Four) (a : Bool) :
    (F.values L u v k a).Holds ((Patchwork.F L u v q d a).val (Box.vertex k)) :=
  b.value v.1 (node_ok L u w.hu v k) ((zone L.grid u v).narrow w.hb) (vertex_mem k) a

theorem Holds.bounds (k : Four) (a : Bool) :
    (F.bounds S L u v k a).Contains (Patchwork.F L u v q d a) :=
  b.bounded v.1 (node_ok L u w.hu v k) (w.sizes L v)
    ((zone L.grid u v).narrow w.hb) (vertex_mem k) a

end Formula
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
