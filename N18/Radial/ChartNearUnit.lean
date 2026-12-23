import N18.Radial.ChartWideAngles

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


def nearU (A : Anchor) (W : Sizes) (a : Bool) := (A.U a).near W.travel
def nearH (A : Anchor) (W : Sizes) (a : Bool) := (A.H a).near W.travel

def radius (A : Anchor) (W : Sizes) :=
  √((real W.α.b)^2+(real (A.wide W).l.b * real W.φ.b)^2)

def reach (A : Anchor) (W : Sizes) :=
  let da := point W.α.b
  let dp := (point (A.wide W).l.b).mul (point W.φ.b)
  W.travel.add ((da.mul da).add (dp.mul dp)).sqrt0

theorem reach_ok (A : Anchor) (W : Sizes) :
    (A.reach W).Holds ((real W.c.b+real W.θ.b)*100/93+A.radius W) := by
  have dp := (point_ok (A.wide W).l.b).mul (point_ok W.φ.b)
  have u := ((point_ok W.α.b).mul (point_ok W.α.b)).add (dp.mul dp)
  rw [← pow_two,← pow_two] at u
  exact W.travel_ok.add (u.sqrt0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))

include b s h hv hy

theorem Holds.nearU (a : Bool) : (A.nearU W a).Holds ((D.U a).val y) := by
  apply (b.U a h hv).near W.travel_ok (D.move_U a h hv hy (s.delta_c hv hy) (s.delta_t hv hy))
  nlinarith only [D.unit a h.good hy,sq_nonneg ((D.H a).val y),sq_abs ((D.U a).val y)]

theorem Holds.nearH (a : Bool) : (A.nearH W a).Holds ((D.H a).val y) := by
  apply (b.H a h hv).near W.travel_ok (D.move_H a h hv hy (s.delta_c hv hy) (s.delta_t hv hy))
  nlinarith only [D.unit a h.good hy,sq_nonneg ((D.U a).val y),sq_abs ((D.H a).val y)]

theorem Holds.latitude_mul :
    cos (D.α.val y)*cos (D.α.val v) ≤ (real (A.wide W).l.b)^2 := by
  have e : cos (D.α.val y) ≤ real (A.wide W).l.b := (b.wide s h hv hy).l.2
  have f : cos (D.α.val v) ≤ real (A.wide W).l.b := (b.wide s h hv hv).l.2
  rw [pow_two]
  exact mul_le_mul e f (latitude_cos hv) ((latitude_cos hy).trans e)

end Anchor
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
