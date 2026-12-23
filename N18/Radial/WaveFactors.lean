import N18.Radial.NorthScore
import Mathlib.Tactic.FinCases

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase

def x2 (R : Frame) := x R ^ 2 - y R ^ 2
def y2 (R : Frame) := 2 * x R * y R
def x4 (R : Frame) := x2 R ^ 2 - y2 R ^ 2
def y4 (R : Frame) := 2 * x2 R * y2 R

/-- The feature at frequency zero, followed by cosine and sine at 1, 2 and 4. -/
def wave : Fin 7 → Frame → ℝ := ![fun _ => 1,x,y,x2,y2,x4,y4]

def amplitude (k : Bool) (A B C : ℝ) : Fin 7 → ℝ :=
  ![A+B+C,A-B,A-B,-(1+extra k)*C,-(1+extra k)*C,extra k*C,extra k*C]

theorem twice_factor (R S : Frame) : twice R S = x2 R * x2 S + y2 R * y2 S := by
  unfold twice cosine sine x2 y2
  ring

theorem four_factor (R S : Frame) : four R S = x4 R * x4 S + y4 R * y4 S := by
  have hs : 2*cosine R S*sine R S = y2 R*x2 S-x2 R*y2 S := by
    unfold cosine sine x2 y2
    ring
  rw [four,twice_factor,hs]
  unfold x4 y4
  ring

theorem angular_factor (k : Bool) (A B C : ℝ) (R S : Frame) :
    angular k A B C R S = ∑ i, wave i R * (amplitude k A B C i * wave i S) := by
  rw [angular,pattern,twice_factor,four_factor,cosine]
  simp [Fin.sum_univ_succ,wave,amplitude]
  ring

theorem wave_meas (i : Fin 7) : Measurable (wave i) := by
  have hx := x_meas
  have hy := y_meas
  change Measurable (fun R => wave i R)
  fin_cases i <;> simp [wave,x4,y4,x2,y2] <;> fun_prop

theorem double_unit {a b : ℝ} (h : a^2+b^2 ≤ 1) :
    (a^2-b^2)^2 + (2*a*b)^2 ≤ 1 := by
  rw [show (a^2-b^2)^2 + (2*a*b)^2 = (a^2+b^2)^2 by ring]
  exact pow_le_one₀ (by positivity) h

theorem abs_unit {a b : ℝ} (h : a^2+b^2 ≤ 1) : |a| ≤ 1 ∧ |b| ≤ 1 := by
  constructor <;> nlinarith only [h,sq_abs a,sq_abs b,sq_nonneg a,sq_nonneg b]

theorem wave_bound (i : Fin 7) (R : Frame) : |wave i R| ≤ 1 := by
  have hs : x R ^2 + y R ^2 ≤ 1 := by rcases size R with h|h <;> linarith
  have hs' : x2 R ^2 + y2 R ^2 ≤ 1 := double_unit hs
  have hs'' : x4 R ^2 + y4 R ^2 ≤ 1 := double_unit hs'
  obtain ⟨a,b⟩ := abs_unit hs
  obtain ⟨c,d⟩ := abs_unit hs'
  obtain ⟨e,f⟩ := abs_unit hs''
  fin_cases i <;> simp [wave,a,b,c,d,e,f]

end Phase

end
end N18.Interpolation.LabelLaw.Ball
