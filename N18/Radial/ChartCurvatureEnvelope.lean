import N18.Radial.ChartCurvatureEnergy

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Finset
variable {ι : Type} [Fintype ι]
variable (B : ι → Wave) (q r u d : ι → ℝ) (D : Rotation)

theorem single_bound (a : Wave) {x : ℝ} (hx : 0 < x) (h : (gram a a : ℝ) ≤ x^2) :
    (∫ R, |wave a D R| ∂uniform) ≤ x :=
  mean_abs_le _ (wave_cont a D) hx ((gram_eq a a D).trans_le h)

theorem pointwise (hu : ∀ i, |u i - q i| ≤ r i) (R : Frame) :
    |signal B u D R| ≤ |signal B q D R| + ∑ i, r i * |wave (B i) D R| := by
  have e : signal B u D R = signal B q D R + ∑ i, (u i-q i)*wave (B i) D R := by
    unfold signal
    simp_rw [sub_mul,sum_sub_distrib]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs ..).trans ?_))
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)

theorem enclosure {x : ℝ} (hu : ∀ i, |u i - q i| ≤ r i)
    (hx : 0 < x) (h : energy B q ≤ x^2) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (gram (B i) (B i) : ℝ) ≤ d i ^ 2) :
    (∫ R, |signal B u D R| ∂uniform) ≤ x + ∑ i, r i * d i := by
  have a := continuous_integrable (cont_signal B q D).abs
  have t (i) : Integrable (fun R => r i * |wave (B i) D R|) uniform :=
    (continuous_integrable (wave_cont (B i) D).abs).const_mul _
  have s : Integrable (fun R => ∑ i, r i * |wave (B i) D R|) uniform :=
    integrable_finsetSum _ (fun i _ => t i)
  refine (integral_mono (continuous_integrable (cont_signal B u D).abs) (a.add s)
    (pointwise B q r u D hu)).trans ?_
  change (∫ R, |signal B q D R| + ∑ i, r i * |wave (B i) D R| ∂uniform) ≤ _
  rw [integral_add _ s,integral_finsetSum _ (fun i _ => t i)]
  · refine add_le_add (signalBound B q D hx h) (sum_le_sum ?_)
    intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (single_bound D _ (hd i) (hs i)) ((abs_nonneg _).trans (hu i))
  · exact a

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
