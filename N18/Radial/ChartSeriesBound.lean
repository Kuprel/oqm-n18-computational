import N18.Radial.ChartSeriesHess

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


structure Enclosure where
  v : Interval
  g : Vector
  h : Matrix

structure Enclosure.Holds (E : Enclosure) (F : Jet) (y : Point) : Prop where
  v : E.v.Holds (F.val y)
  g : ∀ i, (E.g i).Holds (F.grad y i)
  h : ∀ i j, (E.h i j).Holds (F.hess y i j)

def Geometry.bound (G : Geometry) (A : Triple Library) (d : Interval) :=
  let B := A.sample d G.c G.w G.x
  let P := B.bounds G.z G.u
  Enclosure.mk P.v (G.grad B P) (G.hess B P)

theorem Geometry.Holds.bound {G : Geometry} {D : Zone} {a : Bool} {y : Point}
    (h : G.Holds D a y) {e : ℚ} {L : Interval} (hd : L.Holds (e:ℝ)⁻¹)
    (p q : Three) (hx : (D.X a).val y ∈ Icc (-1:ℝ) 1) :
    (G.bound (Triple.catalog e p q) L).Holds (D.combined a e p q) y := by
  have b := Triple.sample_ok p q hd h.c h.w h.x hx
  have r := b.bounds h.z h.u
  constructor
  · rw [Zone.combined_val]
    exact r.v
  · intro i
    rw [Zone.combined_grad]
    exact h.grad b r i
  · intro i j
    rw [Zone.combined_hess]
    exact h.hess b r i j

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
