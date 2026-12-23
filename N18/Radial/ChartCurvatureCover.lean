import N18.Radial.ChartCurvatureRect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

namespace Rect
open Real
variable {X : Rect} {d c y : ℝ} {a : Bool} (tilt : Bool)
    (h : X.Contains d c y) (e : X.passes a = true)
include h e

theorem Contains.mass (b : Bool) :
    (X.amplitude a tilt b).Covers (weight a tilt d c y b) := by
  have hp := (of_decide_eq_true e).1
  have hd : 0 < d := (div_pos (Int.cast_pos.mpr hp) unit_cast).trans_le h.base.1
  have k := h.bias.divide h.base hp
  have l := one_ok.divide h.base hp
  have i := (eps_ok a).mul h.bias
  have j := k.mul (one_ok.add (((eps_ok a).mul h.base).mul h.sine))
  rw [show c/d*(1+sign a*d*sin y) = c/d+sign a*c*sin y by field_simp] at j
  cases b <;> cases tilt
  · exact ⟨one_ok.sub k,l.opp,zero_ok⟩
  · exact ⟨one_ok.sub k,zero_ok,zero_ok⟩
  · exact ⟨j,l.add ((eps_ok a).mul h.sine),zero_ok⟩
  · exact ⟨j,i.mul h.cosine,(i.mul h.sine).opp⟩

theorem Contains.rate :
    (X.rate a tilt).Holds (speed a tilt c y) := by
  obtain ⟨_,z,r,_⟩ := of_decide_eq_true e
  cases tilt
  · exact h.cosine.divide (h.rad.mul (h.divisor a)) r
  · exact ((eps_ok a).mul h.rad).divide (h.divisor a) z

theorem Contains.span :
    (X.span a tilt).Covers (track a tilt d c y) := by
  obtain ⟨_,z,_,r,b⟩ := of_decide_eq_true e
  have k := h.divisor a
  refine ⟨(h.bias.add ((eps_ok a).mul h.sine)).divide k z,
    (h.rad.mul h.cosine).divide k z,h.rate tilt e,?_,h.mass tilt e⟩
  cases tilt
  · change (X.changeRate a false).Holds (accel a false c y)
    simp only [accel,Bool.false_eq_true,if_false,sq]
    exact (h.rate false e).mul ((h.bias.divide (h.rad.mul h.rad) r).sub
      (((eps_ok a).mul h.sine).divide k z))
  · change (X.changeRate a true).Holds (accel a true c y)
    simp only [accel,if_true,sq]
    exact ((h.rad.mul h.bias).mul h.cosine).opp.divide (k.mul k) b

end Rect

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
