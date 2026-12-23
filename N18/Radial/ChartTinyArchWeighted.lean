import N18.Radial.ChartTinyArchDebit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def wide (S : Strip) : Strip := { S with α := 0, β := 1, ord := zero_le_one }

/-- The angular integral on a panel is independent of the radial
variable, including after clipping to a radial subinterval. -/
theorem weighted_eq (S : Strip) {J F : ℝ → ℝ}
    (hj : Measurable J) (hf : Measurable F) (l u : ℝ) :
    (∫ R in S.band l u, F (S.y R)*J (S.angle R) ∂uniform) =
      (∫ R in (wide S).band l u, F (S.y R) ∂uniform) * (∫ y in Icc S.α S.β, J y ∂unitLaw) := by
  let W := wide S
  have h := Cap.avg W ⟨rfl,rfl⟩ hf (hj.indicator (measurableSet_Icc (a := S.α) (b := S.β))) l u
  rw [integral_indicator measurableSet_Icc] at h
  refine Eq.trans ?_ h
  ·
    rw [← integral_indicator (S.band_meas l u),← integral_indicator (W.band_meas l u)]
    refine integral_congr_ae (ae_of_all _ fun R => ?_)
    by_cases hm : R ∈ W.band l u
    · rw [indicator_of_mem hm,show W.angle R = S.angle R from rfl,show W.y R = S.y R from rfl]
      by_cases hp : S.angle R ∈ Icc S.α S.β
      · rw [indicator_of_mem (show R ∈ S.band l u from ⟨hm.1,hp⟩),indicator_of_mem hp]
      rw [indicator_of_notMem (show R ∉ S.band l u from fun h => hp h.2),indicator_of_notMem hp,mul_zero]
    rw [indicator_of_notMem hm,indicator_of_notMem
      (show R ∉ S.band l u from fun h => hm ⟨h.1,(rect_range _ _).2⟩)]

theorem weighted {D : Set Table} {F : Table → ℝ} {J : ℝ → ℝ}
    (s b : Bool) (S : Strip) {l u H P Q M : ℝ} (hl : l ≤ u) (hn : 0 ≤ H) (hq : 0 ≤ Q)
    (hj : Continuous J) (hj0 : ∀ y, 0 ≤ J y)
    (hm : (∫ y in Icc S.α S.β, J y ∂unitLaw) / S.k ≤ M)
    (h : ∀ x ∈ D, ∃ R ∈ S.band l u, x = tag s b R ∧
      F x ≤ H*J (S.angle R)*max 0 (P-Q*(S.y R-l))) :
    Major D F (H*M*gain P Q (u-l)/2) := by
  let G (x : ℝ) := max 0 (P-Q*(x-l))
  have g0 (x : ℝ) : 0 ≤ G x := le_max_left _ _
  have mg : Continuous G := by unfold G; fun_prop
  have ig : Integrable (fun R => G (S.y R)) uniform :=
    continuous_integrable (mg.comp S.y_cont)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hj.continuousOn
  have iG : Integrable (fun R => G (S.y R) * J (S.angle R)) uniform := by
    apply (ig.mul_const K).mono'
      ((mg.measurable.comp S.y_cont.measurable).mul (hj.measurable.comp S.angle_meas)).aestronglyMeasurable
    refine ae_of_all _ fun R => ?_
    have he := hK (S.angle R) (rect_range _ _).2
    rw [Real.norm_eq_abs,abs_of_nonneg (hj0 _)] at he
    change ‖G (S.y R) * J (S.angle R)‖ ≤ G (S.y R)*K
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (g0 _) (hj0 _))]
    exact mul_le_mul_of_nonneg_left he (g0 _)
  refine Major.tile s b _ (S.band_meas l u) _ (iG.const_mul H)
    (fun R => mul_nonneg hn (mul_nonneg (g0 _) (hj0 _))) ?_ ?_
  · intro x hx
    obtain ⟨R,hr,e,f⟩ := h x hx
    exact ⟨R,hr,e,by unfold G; rwa [mul_comm (max _ _),← mul_assoc]⟩
  rw [integral_const_mul,weighted_eq S hj.measurable mg.measurable]
  let I := ∫ y in Icc S.α S.β, J y ∂unitLaw
  have hi : 0 ≤ I := integral_nonneg hj0
  have h0 := (wide S).excess (P := P) ((wide S).band_meas l u) (Set.Subset.refl _) hl hq
  change 2 * (∫ R in (wide S).band l u, G (S.y R) ∂uniform) ≤ (1-0)/S.k*gain P Q (u-l) at h0
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0 hi) hn
  have hv := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (gain_nn (P := P) hq (sub_nonneg.mpr hl))) hn
  change I / S.k ≤ M at hm
  change H * (I / S.k * _) ≤ _ at hv
  change H * (_ * I) ≤ _
  simp only [div_eq_mul_inv] at hh hv
  linarith only [hh,hv]

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
