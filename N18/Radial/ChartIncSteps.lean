import N18.Radial.ChartBandBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


namespace Jet

theorem combine_grad (r A B : Jet) (y : Point) (i : Pair) :
    (r.interpolate A B).grad y i = (B.val y-A.val y)*r.grad y i+
      (A.grad y i + r.val y*(B.grad y i-A.grad y i)) := by
  simp only [interpolate,add,sub,scale,mul,const]
  ring

theorem combine_hess (r A B : Jet) (y : Point) (i j : Pair) :
    (r.interpolate A B).hess y i j = (B.val y-A.val y)*r.hess y i j+
      ((B.grad y i-A.grad y i)*r.grad y j + (B.grad y j-A.grad y j)*r.grad y i) +
      (A.hess y i j+r.val y*(B.hess y i j-A.hess y i j)) := by
  simp only [interpolate,add,sub,scale,mul,const]
  ring

end Jet

open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

namespace Zone

variable (D : Zone) (d : ℝ) (ps : List Patch) (s b : Bool) (k : Fin 13)

def knotSlope (n : Fin 22) := (sumInc n ps-sumInc n lowPairs)*d⁻¹

theorem knot_val (y : Point) (n : Fin 22) :
    (D.atKnot d ps n).val y = sumInc n lowPairs + knotSlope d ps n * D.c.val y := by
  rw [atKnot,Jet.interpolate_val]
  simp only [fraction,Jet.scale,Jet.const,knotSlope,blend]
  ring

theorem knot_grad (y : Point) (n : Fin 22) (i : Pair) :
    (D.atKnot d ps n).grad y i = knotSlope d ps n * D.c.grad y i := by
  rw [atKnot,Jet.combine_grad]
  simp only [fraction,Jet.scale,Jet.const,knotSlope]
  ring

theorem knot_flat (y : Point) (n : Fin 22) (i j : Pair) :
    (D.atKnot d ps n).hess y i j = 0 := by
  rw [atKnot,Jet.combine_hess]
  simp [fraction,Jet.scale,Jet.const,c_flat]

def gapInv := (Lattice.high s b k - Lattice.low s b k)⁻¹

theorem lat_val (y : Point) :
    (D.latRatio s b k).val y = gapInv s b k*(D.α.sin.val y-Lattice.low s b k) := by
  change gapInv s b k * (D.α.sin.sub (Jet.const _)).val y = _
  rw [Jet.sub_val]
  rfl

theorem lat_grad (y : Point) (i : Pair) :
    (D.latRatio s b k).grad y i = gapInv s b k*D.α.sin.grad y i := by
  simp [latRatio,Jet.sub,Jet.add,Jet.scale,Jet.const,gapInv]

theorem lat_hess (y : Point) (i j : Pair) :
    (D.latRatio s b k).hess y i j = gapInv s b k*D.α.sin.hess y i j := by
  simp [latRatio,Jet.sub,Jet.add,Jet.scale,Jet.const,gapInv]

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
