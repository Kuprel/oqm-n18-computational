import N18.Radial.DataParity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


theorem projected_law (v : Direction) :
    uniform.map (fun R => |dot v (axis R)|) = volume.restrict (Icc (0:ℝ) 1) := by
  rw [← absolute_law]
  apply Measure.ext
  intro s hs
  have hm : Measurable (fun R => |dot v (axis R)|) := (continuous_abs.measurable.comp (obs.proj v))
  have he : (∫ R, s.indicator (1 : ℝ → ℝ) |dot v (axis R)| ∂uniform) =
      ∫ R, s.indicator (1 : ℝ → ℝ) |zed R| ∂uniform := by
    exact flatten v v (s := 0) (by simp [dot_self]) (fun _ z => s.indicator 1 |z|)
  have h₁ (x : Frame) : s.indicator (1 : ℝ → ℝ) |dot v (axis x)| =
      ((fun R => |dot v (axis R)|) ⁻¹' s).indicator 1 x := by
    by_cases h : |dot v (axis x)| ∈ s <;> simp [Set.indicator,h]
  have h₂ (x : Frame) : s.indicator (1 : ℝ → ℝ) |zed x| =
      ((fun R => |zed R|) ⁻¹' s).indicator 1 x := by
    by_cases h : |zed x| ∈ s <;> simp [Set.indicator,h]
  simp_rw [h₁,h₂] at he
  rw [integral_indicator_one (hm hs),integral_indicator_one (zed_cont.abs.measurable hs)] at he
  rw [Measure.map_apply hm hs,Measure.map_apply zed_cont.abs.measurable hs,
    ← ofReal_measureReal (μ:=uniform) (s := (fun R => |dot v (axis R)|) ⁻¹' s),he,ofReal_measureReal]

theorem avoid (v : Direction) (r : ℝ) :
    ∀ᵐ R ∂uniform, |dot v (axis R)| ≠ r := by
  have h := congrArg (fun μ : Measure ℝ => μ {r}) (projected_law v)
  have hm : Measurable (fun R => |dot v (axis R)|) := continuous_abs.measurable.comp (obs.proj v)
  rw [Measure.map_apply hm (measurableSet_singleton r),
    measure_singleton] at h
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact h

theorem no_ties (v : Direction) :
    ∀ᵐ R ∂uniform, dot v (axis R) ≠ 0 ∧ roots (dot v (axis R)) ≠ 0 := by
  filter_upwards [avoid v 0,avoid v (1/2),avoid v (37/40)] with R hz ha hb
  have hx : dot v (axis R) ≠ 0 := by simpa using hz
  have h (x y : ℝ) (hy : 0 ≤ y) (h' : |x| ≠ y) : x^2-y^2 ≠ 0 := by
    intro he
    apply h'
    exact (sq_eq_sq₀ (abs_nonneg _) hy).mp (by rw [sq_abs];exact sub_eq_zero.mp he)
  exact ⟨hx,mul_ne_zero (mul_ne_zero hx (h _ _ (by norm_num) ha)) (h _ _ (by norm_num) hb)⟩

def capAxis (R : Frame) := if 0 ≤ zed R then axis R else negAxis (axis R)

theorem cap_height (R : Frame) : (capAxis R).z = |zed R| := by
  unfold capAxis
  split
  · exact (abs_of_nonneg ‹_›).symm
  · exact (abs_of_neg (lt_of_not_ge ‹_›)).symm

theorem cap_obs : Observable capAxis := by
  refine ⟨?_,?_⟩
  · intro w
    have hm := obs.proj w
    have hh : MeasurableSet {R | 0 ≤ zed R} := measurableSet_le measurable_const zed_cont.measurable
    simp only [capAxis,apply_ite (dot w),dot_neg]
    exact Measurable.ite hh hm hm.neg
  · simp_rw [cap_height]
    exact zed_cont.abs.measurable

end
end N18.Interpolation.LabelLaw.Ball
