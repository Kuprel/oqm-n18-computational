import N18.Radial.MeshBorel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

theorem interval_mean {a b u v : ℝ} (ha : u ≤ a) (hb : b ≤ v)
    (f : ℝ → ℝ) :
    (∫ t in Icc u v, (Ioc a b).indicator f t) = ∫ t in Ioc a b, f t := by
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  rw [inter_eq_left.mpr (show Ioc a b ⊆ Icc u v from
    fun _ h => ⟨ha.trans h.1.le,h.2.trans hb⟩)]

theorem arc_mean {a b : ℝ} (h : Latitude a b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in Icc (0:ℝ) 1, (Ioc (sin a) (sin b)).indicator (fun z => f (arcsin z)) z) =
      ∫ u in a..b, f u * cos u := by
  have hl := sin_nonneg_of_nonneg_of_le_pi h.lo (by linarith [h.hi,h.ord,pi_pos])
  have hs := intervalIntegral.integral_comp_mul_deriv (a:=a) (b:=b)
    (f:=sin) (f':=cos) (g:=fun z => f (arcsin z))
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn (hf.comp continuous_arcsin)
  rw [interval_mean hl (sin_le_one _),← intervalIntegral.integral_of_le h.mono,← hs]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le h.ord]
  intro u hu
  simp only [Function.comp_apply,arcsin_sin (by linarith [hu.1,h.lo,pi_pos] : -(π/2) ≤ u)
    (hu.2.trans h.hi)]

theorem sector_mean {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..π, (Ioc a b).indicator f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le pi_pos.le,← integral_Icc_eq_integral_Ioc,
    interval_mean ha hb,intervalIntegral.integral_of_le hab]

theorem rectangle {a b d e : ℝ} (h : Latitude a b)
    (hd : 0 ≤ d) (he : e ≤ π) (hde : d ≤ e)
    {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f)
    (bg : ∀ z ∈ Icc a b, |g z| ≤ 1) (bf : ∀ u ∈ Icc d e, |f u| ≤ 1) :
    (∫ R, (Ioc (sin a) (sin b)).indicator (fun z => g (arcsin z)) (Hats.height R) *
        (Ioc d e).indicator f (longitude R) ∂uniform) =
      (∫ t in a..b, g t * cos t) * ((∫ u in d..e, f u)/π) := by
  have hg' (z : ℝ) (_ : z ∈ Icc (0:ℝ) 1) :
      |(Ioc (sin a) (sin b)).indicator (fun z => g (arcsin z)) z| ≤ 1 := by
    by_cases hz : z ∈ Ioc (sin a) (sin b)
    · rw [indicator_of_mem hz]
      have h₀ : -(π/2) ≤ a := by linarith [h.lo,pi_pos]
      have hm := arcsin_le_arcsin hz.1.le
      have hn := arcsin_le_arcsin hz.2
      rw [arcsin_sin h₀ (h.ord.trans h.hi)] at hm
      rw [arcsin_sin (h₀.trans h.ord) h.hi] at hn
      exact bg _ ⟨hm,hn⟩
    · rw [indicator_of_notMem hz,abs_zero]
      norm_num
  have hf' (u : ℝ) (_ : u ∈ Icc (0:ℝ) π) : |(Ioc d e).indicator f u| ≤ 1 := by
    by_cases hu : u ∈ Ioc d e
    · rw [indicator_of_mem hu]
      exact bf _ ⟨hu.1.le,hu.2⟩
    · rw [indicator_of_notMem hu,abs_zero]
      norm_num
  have v := Bounded.independent
    ((hg.comp continuous_arcsin).measurable.indicator measurableSet_Ioc)
    (hf.measurable.indicator measurableSet_Ioc) hg' hf'
  rw [sector_mean hd he hde] at v
  exact v.trans (congrArg (fun w => w*((∫ u in d..e, f u)/π)) (arc_mean h hg))

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
