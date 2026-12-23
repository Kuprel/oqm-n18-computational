import N18.Radial.MeshChord

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase

/-- The six folded longitude factors as functions of the angle. -/
def factor (i : Slot) (φ : ℝ) :=
  ((if i.1 then 1+cos φ else 1-cos φ)/2) *
    ![(1-cos φ^2)^2,2*cos φ^2*(1-cos φ^2),cos φ^4] i.2

theorem factor_eq {R : Frame} (h : x R^2 + y R^2 = 1)
    {φ : ℝ} (hc : cos φ = x R) (i : Slot) : slot R i = factor i φ := by
  rw [slot,regular h,factor,hc]
  cases i with
  | mk b j => cases b <;> simp [sideWeight]

theorem factor_nn (i : Slot) (φ : ℝ) : 0 ≤ factor i φ := by
  have h : 0 ≤ 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ,sq_nonneg (sin φ)]
  have hl := neg_one_le_cos φ
  have hr := cos_le_one φ
  have ha : 0 ≤ (if i.1 then 1+cos φ else 1-cos φ) := by split <;> linarith
  unfold factor
  refine mul_nonneg (div_nonneg ha (by norm_num)) ?_
  generalize i.2 = j
  fin_cases j <;> simp <;> positivity

def harmonics (i : Slot) (f : ℝ → ℝ) :=
  let s : ℝ := if i.1 then 1 else -1
  ![(6 - 8*f 2 + 2*f 4 + s*(2*f 1 - 3*f 3 + f 5))/32,
    (2 - 2*f 4 + s*(2*f 1 - f 3 - f 5))/16,
    (6 + 8*f 2 + 2*f 4 + s*(10*f 1 + 5*f 3 + f 5))/32] i.2

theorem fifth (φ : ℝ) :
    cos (5*φ) = 16*cos φ ^ 5 - 20*cos φ ^ 3 + 5*cos φ := by
  have h : cos (5*φ) + cos φ = 2*cos (3*φ)*cos (2*φ) := by
    have e := congrArg₂ (· + ·) (cos_add (3*φ) (2*φ)) (cos_sub (3*φ) (2*φ))
    rw [show 3*φ+2*φ=5*φ by ring,show 3*φ-2*φ=φ by ring] at e
    linarith only [e]
  rw [cos_three_mul,cos_two_mul] at h
  linarith only [h]

theorem factor_eq_harmonics (i : Slot) (φ : ℝ) :
    factor i φ = harmonics i (fun k => cos (k*φ)) := by
  have h : cos (4*φ) = 2*(2*cos φ^2-1)^2-1 := by
    rw [show 4*φ=2*(2*φ) by ring,cos_two_mul,cos_two_mul]
  rcases i with ⟨b,j⟩
  cases b <;> fin_cases j <;>
    simp [factor,harmonics,fifth,h,cos_three_mul,cos_two_mul] <;> ring

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
