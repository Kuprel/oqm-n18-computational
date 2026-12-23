import N18.Radial.ThresholdAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase

/-- Longitude weights after averaging over reflection. At a pole these
are the averages of the weights around a whole circle. -/
def widths (R : Frame) : Fin 3 → ℝ :=
  ![(3-4*x2 R+x4 R)/8, (1-x4 R)/4, (3+4*x2 R+x4 R)/8]

theorem regular {R : Frame} (h : x R^2 + y R^2 = 1) :
    widths R = ![(1-x R^2)^2, 2*x R^2*(1-x R^2), x R^4] := by
  have h' : y R ^ 2 = 1 - x R ^ 2 := by linarith
  funext i
  fin_cases i <;> simp [widths,x4,x2,y2,mul_pow,h'] <;> ring

theorem pole_widths {R : Frame} (h : x R^2 + y R^2 = 0) :
    widths R = ![3/8,1/4,3/8] := by
  have hx : x R = 0 := by nlinarith [sq_nonneg (y R)]
  have hy : y R = 0 := by nlinarith [sq_nonneg (x R)]
  funext i
  fin_cases i <;> norm_num [widths,x4,x2,y2,hx,hy]

theorem width_nn (R : Frame) (i : Fin 3) : 0 ≤ widths R i := by
  rcases size R with h|h
  · rw [regular h]
    have hr : 0 ≤ 1-x R^2 := by linarith [sq_nonneg (y R)]
    fin_cases i <;> norm_num <;> positivity
  · rw [pole_widths h]
    fin_cases i <;> norm_num

def sideWeight (R : Frame) (s : Bool) := if s then (1+x R)/2 else (1-x R)/2

theorem side_nn (R : Frame) (s : Bool) : 0 ≤ sideWeight R s := by
  have h : x R ^ 2 + y R ^ 2 ≤ 1 := by rcases size R with e|e <;> linarith
  obtain ⟨a,b⟩ := abs_le.mp (abs_unit h).1
  unfold sideWeight
  split <;> linarith

def slot (R : Frame) (i : Bool × Fin 3) := sideWeight R i.1 * widths R i.2

theorem slot_nn (R : Frame) (i : Bool × Fin 3) : 0 ≤ slot R i :=
  mul_nonneg (side_nn R _) (width_nn R _)

theorem widths_one (R : Frame) : (∑ i, widths R i) = 1 := by
  simp [Fin.sum_univ_succ,widths]
  ring

theorem slot_one (R : Frame) : (∑ i, slot R i) = 1 := by
  simp only [slot,Fintype.sum_prod_type,← Finset.mul_sum,widths_one,mul_one,Fintype.sum_bool]
  simp [sideWeight]
  ring

end Phase

end
end N18.Interpolation.LabelLaw.Ball
