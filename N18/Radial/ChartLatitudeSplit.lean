import N18.Radial.ChartLatitudeInside

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


def refineCell (B : Chart.Series.Block) (b t : Pair) : Chart.Series.Block :=
  ⟨t.1,t.2,b.1,b.2,B.polar,(b.2-b.1+1)/2,(B.dt*9+15)/16+6,
    [(t.1+t.2)/2,t.2],[(b.1+b.2)/2,b.2]⟩

def backup (B : Chart.Series.Block) (b t : Pair) (fuel : ℕ) :=
  ReserveDepth.direct (refineCell B b t) 9460 12600 8 fuel

theorem recover {B : Chart.Series.Block} {u : Chart.Series.Cell} {p t : ℝ}
    {fuel : ℕ} (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (hl : Fixed.Series.limits B = true) (h : backup B u.bias u.tilt fuel = true) :
    Aligned.Ticket Offers.outerPairs (bias p/(7/100)) (surface wide (7/100) (bias p) t) := by
  let C := refineCell B u.bias u.tilt
  have hx := Fixed.Series.stride_ok hl hr
  have ec : bias p ∈ Icc (rad C.c₀) (rad C.c₁) := bias_between place hx
  have et : t ∈ Icc (rad C.t₀) (rad C.t₁) := tilt_between place ht hx
  have ep : C.polar = true ↔ 99/100 ≤ t := hr.1 ▸ place.1
  change ReserveDepth.direct C 9460 12600 8 fuel = true at h
  rw [ReserveDepth.direct_eq] at h
  have hv : C.valid = true := by
    simp only [ReserveDepth.valid,Bool.and_eq_true] at h
    exact h.1.1.2
  obtain ⟨v,r,e⟩ := Chart.Series.Block.closedPlace hv et ec ep
  exact ReserveDepth.ticket hp ht e r ec et h

end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball
