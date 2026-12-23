import N18.Radial.ChartAnchorCorner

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


variable (L : Layout) (u : Chart.Series.Cell)

def node (j : Pair) (p : L.Sites) : Anchor :=
  let h := L.heights p.2.1.1 p.2.1.2.val
  ⟨Pay.ratio (endpoint u.bias j.1), Pay.ratio (endpoint u.tilt j.2), h.1, h.2,
    L.bearing p.2.2.val⟩

theorem node_ok (ht : u.tilt.1 ≤ 1000000 ∧ u.tilt.2 ≤ 1000000) (v : L.Cells) (k : Four) :
    (node L u k.1 (L.location v k.2.1 k.2.2)).Holds (zone L.grid u v) (Box.vertex k) := by
  have x := L.heights_ok v.2.1.1 (Nat.le_of_lt_succ (Layout.place v.2.1.2 k.2.1).isLt)
  have y := L.bearing_ok (Nat.le_of_lt_succ (Layout.place v.2.2 k.2.2).isLt)
  constructor
  · rw [bias_corner]
    exact Pay.ratio_ok _
  · rw [tilt_corner L u v k ht]
    exact Pay.ratio_ok _
  · simp only [Jet.sin,Jet.comp,row_corner]
    exact x.1
  · simp only [Jet.cos,Jet.comp,row_corner]
    exact x.2
  · simp only [Jet.cos,Jet.comp,col_corner]
    exact y

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
