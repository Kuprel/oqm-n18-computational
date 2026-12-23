import N18.Radial.ChartCurvatureCover

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

def metrics (P : Bool → Bool → Box.Three) : Fast.Two Metric :=
  Fast.save2 fun s => matrix (basis (P s))

namespace Rect
def half (X : Rect) (tilt a : Bool) (M : Fast.Two Metric) :=
  let v := (X.span a tilt).vector
  limit (M.get true) v + limit (M.get false) v

def ceiling (X : Rect) (tilt : Bool) (M : Fast.Two Metric) :=
  X.half tilt true M + X.half tilt false M

def valid (X : Rect) : Bool := X.passes true && X.passes false

variable (P : Bool → Bool → Box.Three) (tilt : Bool)
    {X : Rect} {d c y : ℝ} (h : X.Contains d c y)
include h

theorem half_ok {a : Bool} (e : X.passes a = true) :
    cost P tilt d c y true a + cost P tilt d c y false a ≤
      real (X.half tilt a (metrics P)) := by
  have u (s) : cost P tilt d c y s a ≤
      real (limit (matrix (basis (P s))) (X.span a tilt).vector) := by
    rw [cost_eq _ _ _ _ _ h.range]
    exact limit_ok _ _ _ _ (h.span tilt e).coeff
  simp only [half,metrics,Fast.save2_ok,real_add]
  exact add_le_add (u true) (u false)

theorem ceiling_ok (e : X.valid = true) :
    bill P tilt d c y ≤ real (X.ceiling tilt (metrics P)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
  rw [bill,ceiling,real_add]
  exact add_le_add (half_ok P tilt h a) (half_ok P tilt h b)

end Rect

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
