import N18.Radial.MeshFactor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase

set_option maxHeartbeats 900000 in
/-- The sum of the absolute coefficients weighted by the squared
frequency is at most 9/2 for every folded longitude factor. -/
theorem harmonic_error (i : Slot) {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |factor i (blend t a b) - blend t (factor i a) (factor i b)| ≤ 9*(b-a)^2/16 := by
  have h₁ := abs_le.mp (wave_error hab ht 1)
  have h₂ := abs_le.mp (wave_error hab ht 2)
  have h₃ := abs_le.mp (wave_error hab ht 3)
  have h₄ := abs_le.mp (wave_error hab ht 4)
  have h₅ := abs_le.mp (wave_error hab ht 5)
  unfold waveError at h₁ h₂ h₃ h₄ h₅
  simp only [one_mul] at h₁
  rw [factor_eq_harmonics,factor_eq_harmonics,factor_eq_harmonics]
  rcases i with ⟨s,j⟩
  cases s <;> fin_cases j <;>
    simp [harmonics,abs_le] <;>
    unfold blend at * <;>
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,
      h₅.1,h₅.2,sq_nonneg (b-a)]

theorem factor_upper (i : Slot) {a b t φ : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1)
    (hφ : φ = blend t a b) :
    factor i φ ≤ blend t (factor i a + 3*(b-a)^2/4) (factor i b + 3*(b-a)^2/4) := by
  rw [hφ]
  have h := (abs_le.mp (harmonic_error i hab ht)).2
  unfold blend at *
  linarith only [h,sq_nonneg (b-a)]

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
