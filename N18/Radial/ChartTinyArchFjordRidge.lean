import N18.Radial.ChartTinyArchFjordDue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Fixed Fixed.Interval

theorem ridge_le {g : Base} {T : Tilt} (h : Setup g T) {q : ℚ} (d : Dilation g T q)
    {B : Panel} {l u : ℚ} {R : Frame} (hv : (view g B l (Fjord.stretch g*u)).Holds T R)
    (hy : 0 ≤ B.ring.y T R) :
    beam (Floe.ridge g (directions B) l u) (B.ring.y T R / q) ≤
      max 0 (B.ring.y T R + T.offset B.ring.C R B.ring.b) := by
  have hq : (0:ℝ) < q := Rat.cast_pos.mpr d.pos
  have ht : (1:ℝ) ≤ q := by exact_mod_cast d.one
  by_cases hb : beam (Floe.ridge g (directions B) l u) (B.ring.y T R / q) ≤ 0
  · exact hb.trans (le_max_left ..)
  refine le_trans (le_mul_of_one_le_left (le_of_not_ge hb) ht) (le_trans ?_ (le_max_right ..))
  have hg := projected h B l (Fjord.stretch g*u)
  have ep := hg.e
  have yp := hg.y
  have xs := shifted g B l (Fjord.stretch g*u)
  unfold sweepAt at ep yp
  have hj := (hv.1.mul hv.s).mul hv.ik
  have he := (hv.E.flip (B.ring.C.direction B.ring.b)).mul hv.1
  have ha := one_ok.add ((he.mul hv.2.1).flip B.ring.pos)
  have hw := ((hv.E.flip (B.ring.C.direction B.ring.b)).mul d.anchor).mul ((hv.2.1.mul (hv.2.2.1.mul (hj.mul hj))).add (hv.w.mul hv.v))
  refine le_trans (b := (q:ℝ)*((1 + sign B.ring.pos *
    (sign (B.ring.C.direction B.ring.b) * T.e R * T.c * T.t)) * (B.ring.y T R/q) +
    sign (B.ring.C.direction B.ring.b) * T.e R * (T.c/q) *
      (T.t * (T.xi R * (T.c*T.s*T.k⁻¹ * (T.c*T.s*T.k⁻¹))) +
      T.rot.w * side (rect T.rot R).1 (rect T.rot R).2))) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ hq.le
    simp only [beam,Floe.ridge,Fjord.ridge,sweepAt,rat_eq,Fast.Word.a_ok,Fast.Word.add_ok,Fast.Word.prod_ok,
      Fast.Word.one_ok,Fast.Word.flip_ok,Fast.Word.normal_ok,hg.ik,ep,
      yp,hg.dir,hg.c,hg.t,xs,direction_eq]
    exact add_le_add (mul_le_mul_of_nonneg_right ha.1 (div_nonneg hy hq.le)) hw.1
  have cancel (a b c x y : ℝ) : (q:ℝ)*(a*(x/q)+b*(c/q)*y) = a*x + b*c*y := by
    field_simp
  rw [cancel,T.offset_eq,T.drift_eq,Circle.direction_eq,Ring.y]
  apply le_of_eq
  linear_combination (sign B.ring.b * B.ring.C.polarity * T.e R * T.c * T.t *
    (T.xi R-B.ring.C.root)) * sign_sq B.ring.pos

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
