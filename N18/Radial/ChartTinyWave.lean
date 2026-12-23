import N18.Radial.ChartTinyTwins

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole Real

def complete (S : Strip) := S.α = 0 ∧ S.β = 1

theorem avg (S : Strip) (hc : complete S) {F G : ℝ → ℝ}
    (hf : Measurable F) (hg : Measurable G) (l u : ℝ) :
    (∫ R in S.band l u, F (S.y R)*G (S.angle R) ∂uniform) =
      (∫ R in S.band l u, F (S.y R) ∂uniform) * (∫ y, G y ∂unitLaw) := by
  let Y := fun r => S.σ * (S.k*r - S.r)
  have hy : Measurable Y := by unfold Y; fun_prop
  let f := fun r => (Icc l u).indicator F (Y r)
  have h : Measurable f := (hf.indicator measurableSet_Icc).comp hy
  have unit : unitLaw.real univ = 1 := by
    rw [unitLaw,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      volume_real_Icc_of_le zero_le_one,sub_zero]
  have law {J : ℝ → ℝ} (hJ : Measurable J) :
      (∫ R in S.band l u, F (S.y R)*J (S.angle R) ∂uniform) =
      (∫ r, f r ∂unitLaw) * (∫ y, J y ∂unitLaw) := by
    have h₀ : Measurable (fun p : ℝ × ℝ => f p.1 * J p.2) :=
      (h.comp measurable_fst).mul (hJ.comp measurable_snd)
    rw [← integral_indicator (S.band_meas l u),← integral_prod_mul,
      ← (rect_law S.D).map_eq,integral_map (rect_meas S.D).aemeasurable
        h₀.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun R => ?_)
    have ht : S.angle R ∈ Icc S.α S.β := by rw [hc.1,hc.2]; exact (rect_range _ _).2
    have hb : R ∈ S.band l u ↔ S.y R ∈ Icc l u := ⟨fun a => a.1,fun a => ⟨a,ht⟩⟩
    change (S.band l u).indicator _ R =
      (Icc l u).indicator F (S.y R) * J (S.angle R)
    by_cases hR : S.y R ∈ Icc l u
    · rw [indicator_of_mem (hb.mpr hR),indicator_of_mem hR]
    rw [indicator_of_notMem (mt hb.mp hR),indicator_of_notMem hR,zero_mul]
  rw [law hg]
  have e := law (measurable_const (a := (1:ℝ)))
  simp only [mul_one,integral_const,unit,smul_eq_mul] at e
  rw [e]

def wave (i : Axis) (y : ℝ) :=
  (Mesh.factor i.2 (π*y) + Mesh.factor (swap i).2 (π*y))/2

theorem factor_cts (i : Slot) : Continuous (fun y => Mesh.factor i (π*y)) := by
  rcases i with ⟨b,j⟩
  fin_cases j <;> cases b <;> simp [Mesh.factor] <;> fun_prop

theorem wave_cts (i : Axis) : Continuous (wave i) :=
  ((factor_cts _).add (factor_cts _)).div_const _

theorem wave_nn (i : Axis) (y : ℝ) : 0 ≤ wave i y :=
  div_nonneg (add_nonneg (factor_nn _ _) (factor_nn _ _)) (by norm_num)

theorem wave_mean (i : Axis) : (∫ y, wave i y ∂unitLaw) = mean i.2 := by
  have h (j : Slot) : Integrable (fun y => Mesh.factor j (π*y)) unitLaw :=
    (factor_cts j).integrableOn_Icc
  unfold wave
  rw [integral_div,integral_add (h _) (h _),mean_unit,mean_unit,
    show mean (swap i).2 = mean i.2 from rfl]
  ring

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
