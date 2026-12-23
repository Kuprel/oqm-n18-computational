import N18.Radial.LongitudeWeights

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase


def linearSlot (i j : Fin 3) : ℝ :=
  (i.val : ℝ) + j.val - i.val * (j.val : ℝ)

def squareSlot (i j : Fin 3) : ℝ :=
  (if i.val+2=j.val ∨ j.val+2=i.val then 4 else 0) +
  (if i.val*j.val=1 then 6 else 0)

theorem linear_nn (i j : Fin 3) : 0 ≤ linearSlot i j := by
  fin_cases i <;> fin_cases j <;> norm_num [linearSlot]

theorem square_nn (i j : Fin 3) : 0 ≤ squareSlot i j := by
  unfold squareSlot
  split_ifs <;> norm_num

def average (R S : Frame) (f : Fin 3 → Fin 3 → ℝ) :=
  ∑ i, ∑ j, widths R i * widths S j * f i j

theorem linear_average (R S : Frame) :
    average R S linearSlot = 1 - x2 R * x2 S := by
  norm_num [average,Fin.sum_univ_succ,widths,linearSlot]
  ring

theorem square_average (R S : Frame) :
    average R S squareSlot = 3/2 - 2 * x2 R * x2 S + x4 R * x4 S / 2 := by
  norm_num [average,Fin.sum_univ_succ,widths,squareSlot]
  ring

theorem side_average (R S : Frame) (A B : ℝ) :
    (∑ s : Bool, ∑ t : Bool,
      sideWeight R s * sideWeight S t * (if s = t then 2*A else 2*B)) =
      A*(1+x R*x S)+B*(1-x R*x S) := by
  simp [sideWeight]
  ring

end Phase
end
end N18.Interpolation.LabelLaw.Ball
