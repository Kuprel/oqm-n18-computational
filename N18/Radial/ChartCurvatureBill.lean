import N18.Radial.ChartCurvatureIntegral

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Chord N18.Interpolation.LabelLaw.Ball.Offers

variable (P : Bool → Bool → Box.Three) (tilt : Bool) (d c y : ℝ)

def cost (s a : Bool) :=
  ∫ R, |((track a tilt d c y).curve (P s) R).k| ∂uniform

def bill :=
  cost P tilt d c y true true + cost P tilt d c y false true +
    (cost P tilt d c y true false + cost P tilt d c y false false)

theorem bill_eq (hi : Integrable (readout P tilt d c y Two.k) tableLaw) :
    (∫ x, |readout P tilt d c y Two.k x| ∂tableLaw) = bill P tilt d c y := by
  rw [four hi.abs]
  simp only [northTag,tag,readout,value,abs_mul,fold_abs,one_mul,bill,cost]

theorem cost_eq (hc : |c| < 1) (s a : Bool) :
    cost P tilt d c y s a =
      ∫ R, |signal (basis (P s)) (track a tilt d c y).coeff
         ⟨H a c y,W a c y,sign a,track_unit a tilt d hc y,sign_sq a⟩ R| ∂uniform := by
  refine integral_congr_ae (ae_of_all _ fun R => ?_)
  exact congrArg (fun x : ℝ => |x|) ((track a tilt d c y).curve_k (P s) R
    (track_unit a tilt d hc y) (sign_sq a))

def pick (E : Set Table) (b : Bool) (x : Table) : ℝ :=
  Eᶜ.indicator (fun _ => (1:ℝ)) (x.1,b)

theorem pick_meas {E : Set Table} (hE : MeasurableSet E) (b) : Measurable (pick E b) :=
  (measurable_const.indicator hE.compl).comp (measurable_fst.prodMk measurable_const)

theorem pick_mem (E : Set Table) (b) (x) : pick E b x ∈ Icc (0:ℝ) 1 := by
  unfold pick
  by_cases h : (x.1,b) ∈ Eᶜ <;> simp [h]

def amount (E : Set Table) (F : Table → ℝ) :=
  ∫ x, pick E true x * max (F x) 0 + pick E false x * max (-F x) 0 ∂tableLaw

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
