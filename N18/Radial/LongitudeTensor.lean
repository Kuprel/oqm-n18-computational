import N18.Radial.LongitudeProduct

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase


abbrev Slot := Bool × Fin 3

def tensor (R S : Frame) (f : Slot → Slot → ℝ) :=
  ∑ i, ∑ j, slot R i * slot S j * f i j

theorem side_one (R : Frame) : (∑ s, sideWeight R s) = 1 := by
  simp [sideWeight]
  ring

theorem slot_left (R : Frame) (f : Bool → ℝ) :
    (∑ i : Slot, slot R i * f i.1) = ∑ s, sideWeight R s * f s := by
  simp only [Fintype.sum_prod_type,slot,← Finset.sum_mul,← Finset.mul_sum,widths_one,mul_one]

theorem slot_right (R : Frame) (f : Fin 3 → ℝ) :
    (∑ i : Slot, slot R i * f i.2) = ∑ t, widths R t * f t := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [slot,← Finset.sum_mul,side_one,one_mul]

theorem tensor_left (R S : Frame) (f : Bool → Bool → ℝ) :
    tensor R S (fun i j => f i.1 j.1) =
      ∑ s, ∑ t, sideWeight R s * sideWeight S t * f s t := by
  unfold tensor
  simpa only [mul_assoc,← Finset.mul_sum,slot_left] using slot_left R (fun s => ∑ t, sideWeight S t * f s t)

theorem tensor_right (R S : Frame) (f : Fin 3 → Fin 3 → ℝ) :
    tensor R S (fun i j => f i.2 j.2) = average R S f := by
  unfold tensor average
  simpa only [mul_assoc,← Finset.mul_sum,slot_right] using slot_right R (fun s => ∑ t, widths S t * f s t)

theorem tensor_add (R S : Frame) (f g : Slot → Slot → ℝ) :
    tensor R S (fun i j => f i j + g i j) = tensor R S f + tensor R S g := by
  simp only [tensor,mul_add,Finset.sum_add_distrib]

theorem tensor_scalar (R S : Frame) (a : ℝ) (f : Slot → Slot → ℝ) :
    tensor R S (fun i j => a * f i j) = a * tensor R S f := by
  simp only [tensor,Finset.mul_sum,mul_left_comm a]

end Phase
end
end N18.Interpolation.LabelLaw.Ball
