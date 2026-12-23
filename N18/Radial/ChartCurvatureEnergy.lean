import N18.Radial.ChartCurvatureGram

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Finset

theorem mean_abs_le (f : Frame → ℝ) (hf : Continuous f) {K : ℝ} (hk : 0 < K)
    (h : (∫ R, f R * f R ∂uniform) ≤ K^2) : (∫ R, |f R| ∂uniform) ≤ K := by
  have hm : (∫ R, (2*K)*|f R| ∂uniform) ≤ ∫ R, f R * f R + K^2 ∂uniform := by
    refine integral_mono ((continuous_integrable hf.abs).const_mul _)
      ((continuous_integrable (hf.mul hf)).add (integrable_const _)) fun R => ?_
    change 2*K*|f R| ≤ f R * f R + K^2
    nlinarith only [sq_nonneg (K-|f R|),sq_abs (f R)]
  rw [integral_const_mul,integral_add,integral_const,probReal_univ,one_smul] at hm
  · nlinarith only [hm,h,hk]
  · exact continuous_integrable (hf.mul hf)
  · exact integrable_const _

variable {ι : Type} [Fintype ι]

def signal (B : ι → Wave) (u : ι → ℝ) (D : Rotation) (R : Frame) :=
  ∑ i, u i * wave (B i) D R

def energy (B : ι → Wave) (u : ι → ℝ) :=
  ∑ i, ∑ j, (u i * u j) * (gram (B i) (B j) : ℝ)

variable (B : ι → Wave) (u : ι → ℝ) (D : Rotation)

theorem cont_signal : Continuous (signal B u D) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (wave_cont _ _)

theorem energy_eq :
    (∫ R, signal B u D R * signal B u D R ∂uniform) = energy B u := by
  have e (R) : signal B u D R * signal B u D R =
      ∑ i, ∑ j, (u i * u j) * (wave (B i) D R * wave (B j) D R) := by
    simp only [signal,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h (i j) : Integrable
      (fun R => (u i*u j)*(wave (B i) D R * wave (B j) D R)) uniform :=
    (continuous_integrable ((wave_cont _ _).mul (wave_cont _ _))).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  unfold energy
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp only [integral_const_mul,gram_eq]

theorem signalBound {x : ℝ} (hx : 0 < x) (h : energy B u ≤ x^2) :
    (∫ R, |signal B u D R| ∂uniform) ≤ x :=
  mean_abs_le _ (cont_signal B u D) hx ((energy_eq B u D).trans_le h)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
