import N18.Radial.ChartNearUnit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


namespace Anchor
variable {A : Anchor} {W : Sizes} {D : Zone} {v y : Point}
    (b : A.Holds D v) (s : W.Holds D) (h : D.Narrow)
    (hv : v ∈ cube Pair) (hy : y ∈ cube Pair)


def nearX (A : Anchor) (W : Sizes) (a : Bool) :=
  let r := A.reach W
  (A.X a).near ((r.mul (A.X a).normal).add (r.mul r).half)

include s hv hy

theorem Holds.radius_bound (A : Anchor) :
    (D.α.val y-D.α.val v)^2+(real (A.wide W).l.b*(D.φ.val y-D.φ.val v))^2 ≤
      (A.radius W)^2 := by
  have e := pow_le_pow_left₀ (abs_nonneg _) (s.delta_a hv hy) 2
  have f := pow_le_pow_left₀ (abs_nonneg _) (s.delta_p hv hy) 2
  rw [sq_abs] at e f
  rw [radius,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),mul_pow,mul_pow]
  exact add_le_add e (mul_le_mul_of_nonneg_left f (sq_nonneg _))

include b h

theorem Holds.nearX (a : Bool) : (A.nearX W a).Holds ((D.X a).val y) := by
  have x := b.X a h hv
  have r := A.reach_ok W
  have d := (r.mul (x.normal (abs_le.mpr (D.X_mem a h.good hv)))).add (r.mul r).half
  rw [← pow_two] at d
  exact x.near d (D.move_X a h hv hy (s.delta_c hv hy) (s.delta_t hv hy)
    (mul_nonneg (latitude_cos hy) (latitude_cos hv)) (b.latitude_mul s h hv hy)
    (Real.sqrt_nonneg _) (Holds.radius_bound s hv hy A))
    (abs_le.mpr (D.X_mem a h.good hy))

end Anchor
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
