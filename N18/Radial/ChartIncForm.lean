import N18.Radial.ChartIncSteps

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

namespace Zone

variable (D : Zone) (d : ℝ) (ps : List Patch) (s b : Bool) (k : Fin 13)

def changeSlope := knotSlope d ps (nextId s b k)-knotSlope d ps (startId s b k)
def changeBase := (sumInc (nextId s b k) lowPairs:ℝ)-sumInc (startId s b k) lowPairs
def incZ (c : ℝ) := (changeBase s b k + changeSlope d ps s b k * c)*gapInv s b k
def incC (z : ℝ) := knotSlope d ps (startId s b k) +
  (changeSlope d ps s b k*gapInv s b k)*(z-Lattice.low s b k)
def incCZ := changeSlope d ps s b k*gapInv s b k

theorem inc_grad (y : Point) (i : Pair) :
    (D.incidence d ps s b k).grad y i =
      incZ d ps s b k (D.c.val y)*D.α.sin.grad y i +
      incC d ps s b k (D.α.sin.val y)*D.c.grad y i := by
  rw [incidence,Jet.combine_grad]
  simp only [lat_val,lat_grad,knot_val,knot_grad,incZ,incC,changeBase,changeSlope]
  ring

theorem inc_hess (y : Point) (i j : Pair) :
    (D.incidence d ps s b k).hess y i j =
      incZ d ps s b k (D.c.val y)*D.α.sin.hess y i j +
      incCZ d ps s b k*(D.α.sin.grad y i * D.c.grad y j +
        D.α.sin.grad y j * D.c.grad y i) := by
  rw [incidence,Jet.combine_hess]
  simp only [lat_val,lat_grad,lat_hess,knot_val,knot_grad,knot_flat,incZ,incCZ,
    changeBase,changeSlope]
  ring

theorem inc_val (y : Point) :
    (D.incidence d ps s b k).val y =
      (sumInc (startId s b k) lowPairs+knotSlope d ps (startId s b k)*D.c.val y) +
      incZ d ps s b k (D.c.val y) * (D.α.sin.val y-Lattice.low s b k) := by
  rw [incidence,Jet.interpolate_val]
  simp only [lat_val,knot_val,incZ,changeBase,changeSlope,blend]
  ring

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
