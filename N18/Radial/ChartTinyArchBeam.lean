import N18.Radial.ChartTinyArchRamps
import N18.Radial.ChartTinyDeltaBeam

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def beam (L : Beam) (y : ℝ) := L.slope*y + L.bias

theorem beam_at (L : Beam) (y : ℚ) : (L.atY y:ℝ) = beam L y := by
  simp [beam,Beam.atY]

theorem beam_line (L : Beam) {l u : ℚ} (h : l < u) (y : ℝ) :
    line (L.atY l) (L.atY u) ((y-l)/((u:ℝ)-l)) = beam L y := by
  have hu : 0 < (u:ℝ)-l := sub_pos.mpr (Rat.cast_lt.mpr h)
  rw [beam_at,beam_at]
  unfold line beam
  field_simp
  ring

theorem boundary_le (s v : ℚ) {l u : ℚ} {z : ℝ} (hz : z ∈ Icc (l:ℝ) u) (y : ℝ) :
    beam (Beam.boundary s v l u) y ≤ s*y + v*z := by
  rw [beam,Beam.boundary]
  dsimp only
  rw [Rat.cast_mul]
  apply add_le_add le_rfl
  split
  · next hv => exact mul_le_mul_of_nonneg_left hz.1 (by exact_mod_cast hv)
  next hv => exact mul_le_mul_of_nonpos_left hz.2 (by exact_mod_cast (le_of_not_ge hv))

theorem best_le {a b : Beam} (l u : ℚ) (y : ℝ) {v : ℝ}
    (ha : beam a y ≤ v) (hb : beam b y ≤ v) :
    beam (a.best b l u) y ≤ v := by
  rw [Beam.best]
  split <;> assumption

theorem support_le {a b c D y z : ℝ} (hc : 0 < c) (h₁ : a*c ≤ D)
    (h₂ : D ≤ (a+b)*c) :
    (2*a-D/c)*y ≤ a*(y+c*z)+b*max 0 (c*z-y)-D*z := by
  rcases le_total (c*z) y with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)]
  rw [max_eq_right (sub_nonneg.mpr h)]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h)]

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
