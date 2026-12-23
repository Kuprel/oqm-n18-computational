import N18.Radial.ChartTinyGain

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur


namespace Strip
variable (S : Strip) {A : Set Frame} {a b : ℝ}

/-- The corresponding positive-part bound is valid for the full strip
and, by monotonicity, for every measurable subset of it. -/
theorem excess (hm : MeasurableSet A) (h : A ⊆ S.band a b) (hab : a ≤ b)
    {P Q : ℝ} (hq : 0 ≤ Q) :
    2*(∫ i in A, max 0 (P-Q*(S.y i-a)) ∂uniform) ≤ S.weight * gain P Q (b-a) := by
  let f (i : Frame) := P-Q*(S.y i-a)
  let D := {i | 0 ≤ f i}
  have hf : Integrable f uniform :=
    (integrable_const P).sub ((S.y_int.sub (integrable_const a)).const_mul Q)
  have md : MeasurableSet D :=
    measurableSet_le measurable_const
      (measurable_const.sub (measurable_const.mul (S.y_cont.measurable.sub measurable_const)))
  have e : (fun i => max 0 (P-Q*(S.y i-a))) = D.indicator f := by
    funext i
    change max 0 (f i) = _
    by_cases g : i ∈ D
    · rw [indicator_of_mem g,max_eq_right g]
    · rw [indicator_of_notMem g,max_eq_left ((not_le.mp g).le)]
  rw [e, integral_indicator md, Measure.restrict_restrict md]
  exact S.affine (md.inter hm) (Set.inter_subset_right.trans h) hab hq
    hf.integrableOn (ae_of_all _ fun _ => le_rfl)

/-- Integration of an arbitrary feature with a pointwise upper bound
and a linear lower bound for its allocated cost per unit mass. -/
theorem surplus (hm : MeasurableSet A) (h : A ⊆ S.band a b) (hab : a ≤ b)
    {c m H : ℝ} (hH : 0 ≤ H) (hq : 0 ≤ m)
    {f g : Frame → ℝ} (hf : IntegrableOn f A uniform) (hg : IntegrableOn g A uniform)
    (u : ℝ) (hd : ∀ᵐ i ∂uniform.restrict A,
       f i ∈ Icc 0 H ∧ f i*(c+m*(S.y i-a)) ≤ g i) :
    2*(u*(∫ i in A, f i ∂uniform) - ∫ i in A, g i ∂uniform) ≤
      H * (S.weight * gain (u-c) m (b-a)) := by
  have hv : Integrable (fun i => max 0 (u-c-m*(S.y i-a))) uniform :=
    (integrable_const (0:ℝ)).sup
      ((integrable_const (u-c)).sub ((S.y_int.sub (integrable_const a)).const_mul m))
  have le : ∀ᵐ i ∂uniform.restrict A, u*f i-g i ≤ H*max 0 (u-c-m*(S.y i-a)) := by
    filter_upwards [hd] with i hi
    have k' := mul_le_mul (le_max_right 0 (u-c-m*(S.y i-a))) hi.1.2 hi.1.1
      (le_max_left 0 _)
    linarith only [hi.2,k']
  have cmp := integral_mono_ae ((hf.const_mul _).sub hg) (hv.const_mul H).integrableOn le
  simp only [Pi.sub_apply] at cmp
  rw [integral_sub (hf.const_mul _) hg,integral_const_mul,integral_const_mul] at cmp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.excess (P := u-c) hm h hab hq) hH)
  linarith only [cmp]

end Strip

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
