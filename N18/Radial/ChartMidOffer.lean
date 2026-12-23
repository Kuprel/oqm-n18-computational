import N18.Radial.ChartMidGeometry

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Box Real

namespace Site

variable (w : Site)
def offer (s a : Bool) :=
  raw (initial w.pole).shape (final w.outer).shape s w.d w.r w.c w.t a

def cost (s b : Bool) (x y : ℝ) :=
  max 0 (N18.sign b * w.offer s true x y) + max 0 (N18.sign b * w.offer s false x y)

def weight (a : Bool) := w.r * (1 + N18.sign a * w.d * w.t)

theorem offer_eq (s a : Bool) (x y : ℝ) :
    w.offer s a x y =
      (1-w.r)*(Three.ofData (startData w.pole) s).eval
        (coord w.c w.t a x y) (sin x) (axial w.c w.t a) +
      w.weight a*(Three.ofData (endData w.outer) s).eval
        (coord w.c w.t a x y) (sin x) (axial w.c w.t a) := by
  rw [offer,raw,startModel,endModel,Three.channel_eq,Three.channel_eq]
  rfl

theorem offer_spec (s a : Bool) : BiSpec 80 (w.offer s a) := by
  have e := (Cosine.short_spec (short.1 w.pole s) w.c w.t a).times (1-w.r)
  have f := (Cosine.short_spec (short.2 w.outer s) w.c w.t a).times (w.weight a)
  simpa only [← offer_eq] using e.sum f

variable {w}

theorem weight_ok (h : w.Valid) (a : Bool) : |w.weight a| ≤ w.r * 2 := by
  have hr := (ratio_ok h).1
  have h₁ : |N18.sign a * w.d * w.t| ≤ 1 := by
    rw [abs_mul,abs_mul,show |N18.sign a| = 1 by cases a <;> norm_num [N18.sign],
      one_mul,abs_of_pos w.endpoints.1,abs_of_nonneg (tilt_ok h).1]
    exact (mul_le_of_le_one_right w.endpoints.1.le (tilt_ok h).2).trans
      (w.endpoints.2.trans (by norm_num))
  rw [weight,abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) hr

theorem offer_bound (h : w.Valid) (s a : Bool) (x y : ℝ) : |w.offer s a x y| ≤ 8 := by
  rw [offer_eq]
  refine (abs_add_le _ _).trans ?_
  have hx := coord_bound h a x y
  have hz := abs_sin_le_one x
  have hu := axial_bound h a
  have h₀ := Cosine.short_eval (short.1 w.pole s) hx hz hu
  have h₁ := Cosine.short_eval (short.2 w.outer s) hx hz hu
  have hr := ratio_ok h
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr.2))
    (mul_le_mul (weight_ok h a) h₁ (abs_nonneg _) (by have := hr.1; positivity))).trans
      (by linarith only [hr.2])

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
