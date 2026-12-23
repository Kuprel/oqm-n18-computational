import N18.Radial.LongitudeFold

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase


theorem slot_le (R : Frame) (i : Slot) : slot R i ≤ 1 := by
  rw [← slot_one R]
  exact Finset.single_le_sum (fun j _ => slot_nn R j) (Finset.mem_univ i)

theorem width_meas (i : Fin 3) : Measurable (fun R => widths R i) := by
  have hx : Measurable x2 := wave_meas 3
  have ht : Measurable x4 := wave_meas 5
  fin_cases i <;> simp [widths] <;> fun_prop

theorem side_meas (s : Bool) : Measurable (fun R => sideWeight R s) := by
  have h := x_meas
  cases s <;> simp [sideWeight] <;> fun_prop

theorem slot_meas (i : Slot) : Measurable (fun R => slot R i) :=
  (side_meas _).mul (width_meas _)

end Phase

namespace Offers.Node
open Phase

def component (q : Node) (i : Slot) (R : Frame) := q.weight (zed R)*slot R i

variable {q : Node} (hq : q.valid = true)

theorem component_sum (q : Node) (R : Frame) :
    (∑ i, q.component i R) = q.weight (zed R) := by
  simp only [component,← Finset.mul_sum,slot_one,mul_one]

theorem component_meas (q : Node) (i : Slot) : Measurable (q.component i) :=
  (q.cont.comp zed_cont).measurable.mul (slot_meas _)

include hq

theorem component_nn (i : Slot) (R : Frame) : 0 ≤ q.component i R :=
  mul_nonneg (q.range hq _).1 (slot_nn R i)

theorem component_int (i : Slot) : Integrable (q.component i) uniform := by
  refine Integrable.of_bound (q.component_meas i).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun R => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (component_nn hq i R)]
  exact (mul_le_of_le_one_right (q.range hq _).1 (slot_le R i)).trans (q.range hq _).2

end Offers.Node
end
end N18.Interpolation.LabelLaw.Ball
