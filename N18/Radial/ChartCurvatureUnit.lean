import N18.Radial.ChartCurvatureApply

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Chord Real


theorem coordinate_mem {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc (0:ℝ) 1) :
    blend x a b ∈ Icc a b := by
  unfold blend
  constructor
  · linarith only [mul_nonneg hx.1 (sub_nonneg.mpr hab)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab)]

theorem support_unit {g : ℝ → ℝ} {K a b : ℝ} (h : Support g K a b)
    (hab : a ≤ b) :
    Support (fun x => g (blend x a b)) (K*(b-a)^2) 0 1 := by
  rcases hab.eq_or_lt with rfl|hab
  · simp only [Mesh.blend_repeat,sub_self,sq,mul_zero]
    intro x _
    exact ⟨fun _ => g a,fun _ => 0,fun _ => 0,rfl,le_rfl,le_rfl,continuousOn_const,
      fun z _ => ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,by simp⟩⟩
  intro x hx
  let w := fun t => blend t a b
  obtain ⟨f,d,e,hf,hfa,hfb,hc,he⟩ := h _ (coordinate_mem hab.le hx)
  have der (t : ℝ) : HasDerivAt w (b-a) t := by
    unfold w blend
    convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const a).add
      ((hasDerivAt_id' t).mul_const b) using 1 <;> first | rfl | ring
  refine ⟨f ∘ w,fun y => d (w y)*(b-a),fun y => e (w y)*(b-a)^2,hf,?_,?_,
    hc.comp (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun _ ht => coordinate_mem hab.le ht),?_⟩
  · simpa [w,blend] using hfa
  · simpa [w,blend] using hfb
  intro y hy
  rw [interior_Icc] at hy
  have hwy : w y ∈ interior (Icc a b) := by
    rw [interior_Icc]
    unfold w blend
    exact ⟨by linarith only [mul_pos hy.1 (sub_pos.mpr hab)],
      by linarith only [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hab)]⟩
  obtain ⟨g₁,g₂,g₃⟩ := he _ hwy
  refine ⟨g₁.comp y (der y),?_,?_⟩
  · convert (g₂.comp y (der y)).mul_const (b-a) using 1 <;> first | rfl | ring
  · rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right g₃ (sq_nonneg _)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
