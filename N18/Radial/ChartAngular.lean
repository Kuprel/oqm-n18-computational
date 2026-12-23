import N18.Radial.ChartBernstein

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Interval
open Mesh Phase Real

def phased (u : Interval) (b : Bool) := if b then one.add u else one.sub u

def angular (u d : Interval) (i : Slot) :=
  (((u.phased i.1).mul (u.cos2.bern i.2)).half).add d.offset

theorem phased_ok {U : Interval} {x : ℝ} (h : U.Holds x) (b : Bool) :
    (U.phased b).Holds (if b then 1+x else 1-x) := by
  cases b
  · exact one_ok.sub h
  · exact one_ok.add h

theorem angular_ok {U D : Interval} {x d : ℝ} (h : U.Holds (cos x)) (hd : D.Holds d)
    (i : Slot) : (angular U D i).Holds (majorFactor i d x) := by
  have f := bern_ok (cos2_ok h) i.2
  rw [show (cos x^2)^2=cos x^4 by ring] at f
  have k := ((phased_ok h i.1).mul f).half.add (offset_ok hd)
  rw [majorFactor,Mesh.factor,div_mul_eq_mul_div]
  exact k

theorem angular_nonneg {U D : Interval} {x d : ℝ} (h : U.Holds (cos x)) (hd : D.Holds d)
    (i : Slot) : 0 ≤ real (angular U D i).b :=
  le_trans (add_nonneg (Mesh.factor_nn _ _) (by positivity)) (angular_ok h hd i).2

end Chart.Fixed.Interval
end
end N18.Interpolation.LabelLaw.Ball
