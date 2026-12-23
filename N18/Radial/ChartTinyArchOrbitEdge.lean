import N18.Radial.ChartTinyArchOrbitTrim
import N18.Radial.ChartTinyDeltaOrbit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Orbit
open Pole Finset 


open Cap.FastCheck

def tilt (a b : ℝ) (i j : Fin 3) := (a+b)/2 + (a-b)/2 * share i j

theorem tilt_le (a b : ℝ) (i j : Fin 3) :
    tilt a b i j ≤ adjust a b i j ∧ tilt b a i j ≤ adjust a b i j := by
  have h : 0 ≤ share i j := by unfold share; positivity
  unfold tilt adjust
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)) h)
  rw [add_comm b a]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) (by norm_num)) h)

theorem tilt_upper {l u t a b c d z : ℝ} (h : t ∈ Icc l u) (i j : Fin 3)
    (h₁ : tilt (blend l a b) (blend l c d) i j ≤ z)
    (h₂ : tilt (blend u a b) (blend u c d) i j ≤ z) :
    tilt (blend t a b) (blend t c d) i j ≤ z := by
  have e (r : ℝ) : tilt (blend r a b) (blend r c d) i j =
      (1-r)*tilt a c i j + r*tilt b d i j := by unfold tilt blend; ring
  rw [e]
  rw [e] at h₁ h₂
  rcases le_total (tilt a c i j) (tilt b d i j) with k|k
  · linarith only [h₂,mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr k)]
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr k)]

theorem adjust_upper {l u t a b c d z : ℝ} (h : t ∈ Icc l u) (i j : Fin 3)
    (h₁ : adjust (blend l a b) (blend l c d) i j ≤ z)
    (h₂ : adjust (blend u a b) (blend u c d) i j ≤ z) :
    adjust (blend t a b) (blend t c d) i j ≤ z := by
  rcases le_total (blend t c d) (blend t a b) with k|k
  · unfold adjust
    rw [abs_of_nonneg (sub_nonneg.mpr k)]
    exact tilt_upper h i j ((tilt_le ..).1.trans h₁) ((tilt_le ..).1.trans h₂)
  unfold adjust
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr k),add_comm (blend t a b)]
  exact tilt_upper h i j ((tilt_le ..).2.trans h₁) ((tilt_le ..).2.trans h₂)

end Arch.Orbit


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
