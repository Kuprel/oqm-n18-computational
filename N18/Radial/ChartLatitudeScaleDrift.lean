import N18.Radial.ChartLatitudeScaleData
import N18.Radial.ChartTinyArchOmit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval
open N18.Radial.TinyNative.Delta.Vary

theorem ridge_scaled {g : Base} {T : Tilt} (h : Setup g T) {B : Panel} {l u : ℚ}
    {R : Frame} (hv : (view g B l u).Holds T R) (hy : 0 ≤ B.ring.y T R) :
    ((ridge g (directions B) l u).slope : ℝ) * B.ring.y T R + T.c * intercept g (directions B) l u ≤
      B.ring.y T R + T.offset B.ring.C R B.ring.b := by
  have hg := projected h B l u
  have ep := hg.e
  have yp := hg.y
  have xs := shifted g B l u
  unfold sweepAt at ep yp
  have hj := (hv.1.mul hv.s).mul hv.ik
  have he := (hv.E.flip (B.ring.C.direction B.ring.b)).mul hv.1
  have ha := one_ok.add ((he.mul hv.2.1).flip B.ring.pos)
  have hw := (hv.E.flip (B.ring.C.direction B.ring.b)).mul ((hv.2.1.mul (hv.2.2.1.mul (hj.mul hj))).add (hv.w.mul hv.v))
  refine le_trans (b := (1 + sign B.ring.pos *
    (sign (B.ring.C.direction B.ring.b) * T.e R * T.c * T.t)) * B.ring.y T R +
    sign (B.ring.C.direction B.ring.b) * T.e R * T.c *
      (T.t * (T.xi R * (T.c*T.s*T.k⁻¹ * (T.c*T.s*T.k⁻¹))) +
      T.rot.w * side (rect T.rot R).1 (rect T.rot R).2)) ?_ ?_
  · simp only [ridge,intercept,rat_eq,Fast.Word.a_ok,Fast.Word.add_ok,Fast.Word.prod_ok,
      Fast.Word.one_ok,Fast.Word.flip_ok,Fast.Word.normal_ok,hg.ik,ep,
      yp,hg.dir,hg.c,hg.t,xs,direction_eq]
    apply add_le_add (mul_le_mul_of_nonneg_right ha.1 hy)
    exact (mul_le_mul_of_nonneg_left hw.1 T.bias.1).trans_eq (by ring)
  rw [T.offset_eq,T.drift_eq,Circle.direction_eq,Ring.y]
  apply le_of_eq
  linear_combination (sign B.ring.b * B.ring.C.polarity * T.e R * T.c * T.t *
    (T.xi R-B.ring.C.root)) * sign_sq B.ring.pos


end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
