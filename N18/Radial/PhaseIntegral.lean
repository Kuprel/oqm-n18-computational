import N18.Radial.PhaseBounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase

theorem cancel (f : Frame → Frame → ℝ)
    (h : ∃ L : Frame, (∀ R : Frame, zed (L*R) = zed R) ∧
                    ∀ R S : Frame, f (L*R) S = -f R S)
    (g : ℝ → ℝ) (S : Frame) :
    (∫ R, g (zed R)*f R S ∂uniform) = 0 := by
  obtain ⟨L,hl,hf⟩ := h
  have e := N18.Frames.change L (fun R => g (zed R)*f R S)
  simp only [hl,hf,mul_neg,integral_neg] at e
  linarith only [e]

theorem int_weight {g : ℝ → ℝ} (hg : Integrable (fun R => g (zed R)) uniform)
    {f : Frame → ℝ} (hf : Measurable f) (hb : ∀ R, |f R| ≤ 1) :
    Integrable (fun R => g (zed R)*f R) uniform := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun R => ?_)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

theorem angular_mean (k : Bool) (A B C : ℝ) (S : Frame) {g : ℝ → ℝ}
    (hg : Integrable (fun R => g (zed R)) uniform) :
    (∫ R, g (zed R)*angular k A B C R S ∂uniform) =
      (A+B+C)*(∫ R, g (zed R) ∂uniform) := by
  have h₁ : Integrable (fun R => g (zed R)*cosine R S) uniform :=
    int_weight hg (cos_meas measurable_id measurable_const) (fun R => cos_bound R S)
  have h₂ : Integrable (fun R => g (zed R)*twice R S) uniform :=
    int_weight hg (two_meas measurable_id measurable_const) (fun R => two_bound R S)
  have h₄ : Integrable (fun R => g (zed R)*four R S) uniform :=
    int_weight hg (four_meas measurable_id measurable_const) (fun R => four_bound R S)
  let a := A+B+C
  let b := A-B
  let c := -C*(1+extra k)
  let d := C*extra k
  have e (R : Frame) : g (zed R)*angular k A B C R S =
      a*g (zed R) + b*(g (zed R)*cosine R S) +
      c*(g (zed R)*twice R S) + d*(g (zed R)*four R S) := by
    unfold angular pattern a b c d
    ring
  have h : Integrable (fun R => a*g (zed R)+b*(g (zed R)*cosine R S)) uniform :=
    (hg.const_mul a).add (h₁.const_mul b)
  have ht : Integrable (fun R => a*g (zed R)+b*(g (zed R)*cosine R S) +
      c*(g (zed R)*twice R S)) uniform := h.add (h₂.const_mul c)
  simp_rw [e]
  rw [integral_add ht (h₄.const_mul d),integral_add h (h₂.const_mul c),
    integral_add (hg.const_mul a) (h₁.const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    cancel cosine move_cosine, cancel twice move_twice,cancel four move_four]
  simp only [a,mul_zero,add_zero]
end Phase

end
end N18.Interpolation.LabelLaw.Ball
