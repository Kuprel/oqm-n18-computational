import N18.Radial.ChartTinyArchRiseBase

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Floe (Dilation)
open Fixed Fixed.Interval

theorem ridge_le {g : Base} {T : Tilt} (h : Setup g T) {q : ℚ} (d : Dilation g T q)
    {B : Panel} {l u : ℚ} {R : Frame} (hv : (view g B l (Fjord.stretch g*u)).Holds T R)
    (hy : 0 ≤ B.ring.y T R) :
    (q:ℝ)*beam (Floe.ridge g (directions B) l u) (B.ring.y T R / q) ≤
      max 0 (B.ring.y T R + T.offset B.ring.C R B.ring.b) := by
  have hq : (0:ℝ) < q := Rat.cast_pos.mpr d.pos
  refine le_trans ?_ (le_max_right ..)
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

open Arch.Directed
open Floe (Dilation Account larger lower)
variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p p' : Arch.Directed.Pair}

theorem partner_due (h : Setup g Q.T) {q : ℚ} (d : Dilation g Q.T q)
    (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north ≠ true) (hp : p.check = true) (hd : Account q p p')
    (h₀ : 0 ≤ l) {f : ℚ} (hf : l ≤ f) (hu : f < u)
    {x : Table} (hx : x ∈ (panel Q.T B (q*f) (q*u)).cut 1) :
    beam ((Floe.ridge g (directions B) l u).times (lead r g (directions B) l (Fjord.stretch g*u)))
      (B.ring.y Q.T x.1.1/q) ≤ fees q (Arch.Directed.net Q p') x := by
  have hx' := larger d (h₀.trans hf) hu hx
  have hz := B.sector.other _ hx.1.1 (fun e => hn ((north_iff B).mpr e))
  have hi : x ∈ B.sector.area Q.T l (↑(Fjord.stretch g*u):ℝ) :=
    ⟨hx'.1.1.1,⟨(Rat.cast_le.mpr hf).trans hx'.1.1.2.1.1,hx'.1.1.2.1.2⟩,hx'.1.1.2.2⟩
  have hv := sight h hb hi
  have hy : 0 ≤ B.ring.y Q.T x.1.1 := (Rat.cast_nonneg.mpr h₀).trans hi.2.1.1
  have ha : (0:ℝ) ≤ lead r g (directions B) l (Fjord.stretch g*u) := Rat.cast_nonneg.mpr (toll_nn ..)
  have hb' : (0:ℝ) ≤ follow r g (directions B) l (Fjord.stretch g*u) := Rat.cast_nonneg.mpr (toll_nn ..)
  let z := Vane.longitude (positionAt g B l (Fjord.stretch g*u))
  apply (le_div_iff₀' (Rat.cast_pos.mpr d.pos : (0:ℝ)<q)).mpr
  refine le_trans ?_ (lower (y := z) d.pos.le hd
    ((projected h B l (Fjord.stretch g*u)).longitude hv) Q)
  rw [beam_times,mul_left_comm (q:ℝ),bill_partner (rate_ok hp z).2 hz,mul_zero,sub_zero,congrArg Q.f (B.sector.tag_eq _ hi)]
  refine le_trans ?_ (full_price h k hx.1.2 hv hy)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (Rise.ridge_le h d hv hy) ha)
    (mul_nonneg hb' (le_max_left ..))

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
