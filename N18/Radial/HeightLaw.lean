import N18.Radial.FrameAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


def low (b : ℝ) := {R : Frame | |zed R| ≤ b}

theorem low_meas (b : ℝ) : MeasurableSet (low b) :=
  measurableSet_le zed_cont.abs.measurable measurable_const

def high (b : ℝ) (R : Frame) := 1-((low b).indicator (1 : Frame → ℝ)) R

theorem high_int (b : ℝ) : Integrable (high b) uniform :=
  (integrable_const 1).sub ((integrable_const 1).indicator (low_meas b))

theorem high_mean (b : ℝ) :
    (∫ R, high b R ∂uniform) = 1-uniform.real (low b) := by
  unfold high
  rw [integral_sub (integrable_const 1) ((integrable_const 1).indicator (low_meas b)),
    integral_const,probReal_univ,one_smul,integral_indicator_one (low_meas b)]

theorem slope_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    uniform.real (low a) ≤ (a+b)/2 ∧ (a+b)/2 ≤ uniform.real (low b) := by
  let f (t : ℝ) (R : Frame) := max (|zed R|-t) 0
  have hi (t) : Integrable (f t) uniform :=
    continuous_integrable ((zed_cont.abs.sub continuous_const).max continuous_const)
  have hp (R : Frame) : (b-a)*high b R ≤ f a R-f b R ∧
      f a R-f b R ≤ (b-a)*high a R := by
    by_cases h : |zed R| ≤ a
    · have h' := h.trans hab.le
      simp [high,low,h,h',f]
    by_cases h' : |zed R| ≤ b
    · have ha' := sub_nonneg.mpr (le_of_not_ge h)
      simp only [high,f,indicator_of_notMem (show R ∉ low a from h),
        indicator_of_mem (show R ∈ low b from h'),Pi.one_apply,
        max_eq_left ha',max_eq_right (sub_nonpos.mpr h')]
      constructor <;> linarith
    · simp only [high,f,indicator_of_notMem (show R ∉ low a from h),
        indicator_of_notMem (show R ∉ low b from h'),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge h'))]
      constructor <;> linarith
  have hd : Integrable (fun R => f a R - f b R) uniform := (hi a).sub (hi b)
  have h₁ := integral_mono ((high_int b).const_mul (b-a)) hd (fun R => (hp R).1)
  have h₂ := integral_mono hd ((high_int a).const_mul (b-a)) (fun R => (hp R).2)
  have hs (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
      (∫ R, f t R ∂uniform) = (1-t)^2/2 := tail_mean ht ht'
  rw [integral_sub (hi a) (hi b),hs a ha (hab.trans hb),hs b (ha.trans hab.le) hb,
    integral_const_mul,high_mean] at h₁ h₂
  constructor
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
    linarith only [h₂]
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
    linarith only [h₁]

theorem low_mass {b : ℝ} (hb : 0 ≤ b) (h : b < 1) : uniform.real (low b) = b := by
  apply le_antisymm
  · by_contra! he
    let c := min (uniform.real (low b)) ((b+1)/2)
    have hc : b < c := lt_min he (by linarith only [h])
    have hc' : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [h])
    have le : c ≤ uniform.real (low b) := min_le_left _ _
    linarith only [(slope_bounds hb hc hc').1,hc,le]
  · by_contra! he
    have hm : 0 ≤ uniform.real (low b) := measureReal_nonneg
    linarith only [(slope_bounds hm he h).2,he]

theorem absolute_law :
    uniform.map (fun R => |zed R|) = volume.restrict (Icc (0:ℝ) 1) := by
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply zed_cont.abs.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  change uniform (low b) = _
  rcases lt_or_ge b 0 with hb|hb
  · have he : low b = ∅ := Set.eq_empty_of_forall_notMem fun R =>
      not_le.mpr (hb.trans_le (abs_nonneg _))
    have hi : Iic b ∩ Icc (0:ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hb.not_ge (h.2.1.trans h.1)
    rw [he,hi,measure_empty,measure_empty]
  rcases lt_or_ge b 1 with h|h
  · have hi : Iic b ∩ Icc (0:ℝ) 1 = Icc 0 b := by
      ext x
      exact ⟨fun hx => ⟨hx.2.1,hx.1⟩,fun hx => ⟨hx.2, hx.1,hx.2.trans h.le⟩⟩
    conv_rhs => rw [hi,Real.volume_Icc,sub_zero,← low_mass hb h,ofReal_measureReal]
  · have he : low b = univ := Set.eq_univ_of_forall fun R => (zed_bound R).trans h
    have hi : Iic b ∩ Icc (0:ℝ) 1 = Icc 0 1 :=
      inter_eq_self_of_subset_right (fun _ hx => hx.2.trans h)
    rw [he,hi,measure_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one]

end
end N18.Interpolation.LabelLaw.Ball
