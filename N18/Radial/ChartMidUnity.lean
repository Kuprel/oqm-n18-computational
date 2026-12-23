import N18.Radial.ChartMidExpectation
import N18.Radial.ChartMidLocal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Mesh Real
def unity : V 9 := ![0,1,0,0,0,1,0,0,0]

theorem unity_size : l1 unity = 2 := by
  norm_num [l1,Fin.sum_univ_succ,unity]

theorem unity_dot (p : V 9) : Shells.inner p unity = p 1 + p 5 := by
  norm_num [Shells.inner,Fin.sum_univ_succ,unity]
  rfl

theorem BiSpec.frame_meas {n : ℕ} {f : ℝ → ℝ → ℝ} (h : BiSpec n f) :
    Measurable (fun R => f (latitude R) (longitude R)) :=
  h.cont.measurable.comp (latitude_cont.measurable.prodMk longitude_meas)

namespace Strip
variable (L : Strip) (k : Choice) (w : Site)

def observe (R : Frame) := L.localVec w k (latitude R) (longitude R)

theorem observe_unity (R : Frame) : Shells.inner (L.observe k w R) unity = 1 := by
  rw [unity_dot]
  change L.shape 0 (latitude R)*tone 0 (longitude R) +
    L.shape 1 (latitude R)*tone 0 (longitude R) = _
  norm_num [shape,tone,frequency]

theorem observe_meas (i : Fin 9) : Measurable (fun R => L.observe k w R i) :=
  (L.local_spec w k i).frame_meas

variable {w}
theorem observe_int (h : w.Valid) : Moment.Finite uniform (L.observe k w) := by
  intro i
  refine Integrable.of_bound (L.observe_meas k w i).aestronglyMeasurable 50
    (ae_of_all _ fun R => ?_)
  rw [Real.norm_eq_abs]
  exact L.local_bound k h _ _ i

theorem pair_int (h : w.Valid) (i j : Fin 9) :
    Integrable (fun R => L.observe k w R i * L.observe k w R j) uniform := by
  refine Integrable.of_bound ((L.observe_meas k w i).mul
    (L.observe_meas k w j)).aestronglyMeasurable (50*50)
    (ae_of_all _ fun R => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (L.local_bound k h _ _ i) (L.local_bound k h _ _ j)
    (abs_nonneg _) (by norm_num)

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
