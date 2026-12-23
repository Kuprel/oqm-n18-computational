import N18.Radial.ChartAnchorSite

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


structure Stride where
  c : Interval
  θ : Interval

structure Stride.Holds (S : Stride) (u : Chart.Series.Cell) : Prop where
  c : S.c.Holds (rad u.bias.2 - rad u.bias.1)
  θ : S.θ.Holds (Chart.Series.angle u.tilt.2 - Chart.Series.angle u.tilt.1)
  hc : rad u.bias.1 ≤ rad u.bias.2
  ht : Chart.Series.angle u.tilt.1 ≤ Chart.Series.angle u.tilt.2
  hb : u.bias.1 ≤ 70000 ∧ u.bias.2 ≤ 70000
  hu : u.tilt.1 ≤ 1000000 ∧ u.tilt.2 ≤ 1000000

def Stride.sizes (S : Stride) (L : Layout) (n : Fin 13) : Sizes :=
  ⟨S.c,S.θ,L.vertical n,L.horizontal⟩

theorem Stride.Holds.sizes {u : Chart.Series.Cell} {S : Stride}
    (h : S.Holds u) (L : Layout) (v : L.Cells) :
    (S.sizes L v.2.1.1).Holds (zone L.grid u v) := by
  refine ⟨h.c,h.θ,?_,?_,h.hc,h.ht⟩
  · have e := L.vertical_ok v.2.1.1
    rw [← L.yGap v.2.1.1 v.2.1.2.val] at e
    exact e
  · have e := L.horizontal_ok
    rw [← L.xGap v.2.2.val] at e
    exact e

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
