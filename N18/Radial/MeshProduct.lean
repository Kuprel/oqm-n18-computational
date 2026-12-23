import N18.Radial.MeshHeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase

def bilinear (t s x₀₀ x₀₁ x₁₀ x₁₁ : ℝ) :=
  blend t (blend s x₀₀ x₀₁) (blend s x₁₀ x₁₁)

theorem product {f g t s u v w z : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hu : f ≤ blend t u v) (hw : g ≤ blend s w z) :
    f*g ≤ bilinear t s (u*w) (u*z) (v*w) (v*z) := by
  refine (mul_le_mul hu hw hg (hf.trans hu)).trans_eq ?_
  unfold bilinear blend
  ring

def majorFactor (i : Slot) (δ φ : ℝ) := factor i φ + 3*δ^2/4

def tensorCap (i : Slot) (c d t s u v : ℝ) :=
  bilinear t s (u*majorFactor i (d-c) c) (u*majorFactor i (d-c) d)
    (v*majorFactor i (d-c) c) (v*majorFactor i (d-c) d)

variable {a b c d t s l u : ℝ} (h : Latitude a b) (ha : c ≤ d)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hu : l < u)

include h ha ht hs hu

theorem right_product (i : Slot) (hl : l ≤ sin a) :
    (sin (blend t a b)-l)/(u-l)*factor i (blend s c d) ≤
      tensorCap i c d t s
        ((sin a-l)/(u-l) + sin b*(b-a)^2/(8*(u-l)))
        ((sin b-l)/(u-l) + sin b*(b-a)^2/(8*(u-l))) := by
  have hq := ((h.sub (between h.ord ht)).1).mono
  refine product (div_nonneg (sub_nonneg.mpr (hl.trans hq)) (sub_nonneg.mpr hu.le))
    (factor_nn _ _) ?_ (factor_upper i ha hs rfl)
  have g := (rising h ht hu).2
  unfold blend at *
  linarith only [g]

theorem left_product (i : Slot) (hb : sin b ≤ u) :
    (1-(sin (blend t a b)-l)/(u-l))*factor i (blend s c d) ≤
      tensorCap i c d t s
        (1-(sin a-l)/(u-l)) (1-(sin b-l)/(u-l)) := by
  have hq := ((h.sub (between h.ord ht)).2).mono
  have hp := (div_le_one (sub_pos.mpr hu)).mpr (show sin (blend t a b)-l ≤ u-l by linarith only [hq,hb])
  refine product (sub_nonneg.mpr hp) (factor_nn _ _) ?_ (factor_upper i ha hs rfl)
  have g := (rising h ht hu).1
  unfold blend at *
  linarith only [g]

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
