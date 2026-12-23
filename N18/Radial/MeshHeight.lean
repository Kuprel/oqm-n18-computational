import N18.Radial.MeshError

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

structure Latitude (a b : ℝ) : Prop where
  lo : 0 ≤ a
  ord : a ≤ b
  hi : b ≤ π/2

variable {a b t : ℝ}

theorem Latitude.mono (h : Latitude a b) : sin a ≤ sin b :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.lo,pi_pos]) h.hi h.ord

theorem Latitude.nn (h : Latitude a b) : 0 ≤ sin b :=
  sin_nonneg_of_nonneg_of_le_pi (h.lo.trans h.ord) (by linarith [h.hi,pi_pos])

theorem Latitude.sub (h : Latitude a b) {x : ℝ} (hx : x ∈ Icc a b) :
    Latitude a x ∧ Latitude x b :=
  ⟨⟨h.lo,hx.1,hx.2.trans h.hi⟩,⟨h.lo.trans hx.1,hx.2,h.hi⟩⟩

theorem between {a b t : ℝ} (h : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    blend t a b ∈ Icc a b := by
  unfold blend
  exact ⟨by linarith only [mul_nonneg ht.1 (sub_nonneg.mpr h)],
    by linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]⟩

theorem sin_upper (h : Latitude a b) (ht : t ∈ Icc (0:ℝ) 1) :
    sin (blend t a b) ≤ blend t (sin a) (sin b) + sin b * (b-a)^2/8 := by
  refine chord ?_ h.nn h.ord ht
  intro x _
  refine ⟨sin,cos,fun y => -sin y,rfl,le_rfl,le_rfl,continuous_sin.continuousOn,?_⟩
  intro y hy
  exact ⟨hasDerivAt_sin y,hasDerivAt_cos y,neg_le_neg (h.sub (interior_subset hy)).2.mono⟩

theorem sin_lower (h : Latitude a b) (ht : t ∈ Icc (0:ℝ) 1) :
    blend t (sin a) (sin b) ≤ sin (blend t a b) := by
  have he : Chord.Support (fun x => -sin x) 0 a b := by
    intro x _
    refine ⟨fun y => -sin y,fun y => -cos y,sin,rfl,le_rfl,le_rfl,by fun_prop,?_⟩
    intro y hy
    refine ⟨(hasDerivAt_sin y).neg,?_,?_⟩
    · rw [← neg_neg (sin y)]
      exact (hasDerivAt_cos y).neg
    · simpa using (h.sub (interior_subset hy)).1.nn
  have g := chord he le_rfl h.ord ht
  unfold blend at *
  linarith only [g]

/-- Error in a rising affine basis on one of the height intervals. -/
theorem rising {l u : ℝ} (h : Latitude a b) (ht : t ∈ Icc (0:ℝ) 1) (hl : l < u) :
    (sin (blend t a b) - l)/(u-l) - blend t ((sin a-l)/(u-l)) ((sin b-l)/(u-l))
      ∈ Icc 0 (sin b*(b-a)^2/(8*(u-l))) := by
  have hd := sub_pos.mpr hl
  have h₁ := sin_lower h ht
  have h₂ := sin_upper h ht
  unfold blend at *
  constructor <;> field_simp <;> linarith only [h₁,h₂]

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
