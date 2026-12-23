import N18.Harmonic.Signs
import N18.Harmonic.Point

/-!
# From the checked polynomials to the price function on a latitude
-/
noncomputable section
namespace N18.Harmonic.Shield
open Tiny

variable {m : Bool} {j : Segment} {w : Offer} {t : ℕ} {x : ℝ}

theorem polynomial_value (m : Bool) (p : Poly) (x : ℝ) :
    value (polynomial m p) x =
      (dilNum m:ℝ) * plane p (ax m x) (ay m x) := by
  cases m <;> simp only [polynomial,dilNum,value,plane,ax,ay,dil,Bool.false_eq_true,↓reduceIte] <;>
    push_cast <;> ring

theorem inter_value (w : Offer) (ht : knot j.castSucc ≤ t) (ht' : t ≤ knot j.succ)
    (x y : ℝ) :
    plane (interpolate j w t) x y =
      (U:ℝ) * ((knot j.succ:ℝ)-knot j.castSucc) *
      H * pairing (mark w) (atomAt (coord t) x y) := by
  have hl : atKnot j.castSucc ≤ coord t := coord_mono.monotone ht
  have hr : coord t ≤ atKnot j.succ := coord_mono.monotone ht'
  have hb : (0:ℝ) < (knot j.succ:ℝ)-knot j.castSucc :=
    sub_pos.mpr (Nat.cast_lt.mpr (knot_mono Fin.castSucc_lt_succ))
  rw [point_pairing,tent_formula hl hr,mark_fiber,mark_fiber]
  simp only [leftPart,rightPart,atKnot,coord,← sub_div,div_div_div_cancel_right₀ u_pos.ne',
    interpolate,plane,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [Nat.cast_sub ht,Nat.cast_sub ht']
  have := h_pos
  field_simp
  ring

theorem endpoint_ok {a : Shield.Lines} (ht : knot j.castSucc ≤ t) (ht' : t ≤ knot j.succ)
    (hx : |x| ≤ 1) (h : endpoint m j w a t = true) :
    H * pairing (mark w) (atomAt (coord t) (ax m x) (ay m x)) ≤ a.limit x * coord t := by
  unfold endpoint at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  have hk := (knot_mono (Fin.castSucc_lt_succ (i:=j)))
  have hi : 0 ≤ (knot j.succ:ℤ)-knot j.castSucc := sub_nonneg.mpr (Int.ofNat_le.mpr hk.le)
  have e := both_sides (by positivity) h.1 h.2 hx
  rw [polynomial_value,inter_value _ ht ht'] at e
  have hn : 0 < (dilNum m:ℝ) := by cases m <;> norm_num [dilNum]
  have hb := sub_pos.mpr ((Nat.cast_lt (α:=ℝ)).mpr hk)
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_sub] at e
  unfold coord at e
  rw [coord,← mul_div_assoc,le_div_iff₀ u_pos]
  apply le_of_mul_le_mul_left _ (mul_pos hn hb)
  linarith only [e]

theorem span_ok {l r : ℕ} {z : ℝ} {a : Shield.Lines}
    (hl : knot j.castSucc ≤ l) (hr : r ≤ knot j.succ)
    (hz : coord l ≤ z) (hz' : z ≤ coord r) (hx : |x| ≤ 1)
    (h : endpoint m j w a l = true) (h' : endpoint m j w a r = true) :
    H * pairing (mark w) (atomAt z (ax m x) (ay m x)) ≤ a.limit x * z := by
  have he := hz.trans hz'
  have hlr := coord_mono.le_iff_le.mp he
  obtain ⟨u,rfl⟩ := Mix.get hz hz'
  rw [atomAt_linear (j:=j) (coord_mono.monotone hl) (coord_mono.monotone hr) he]
  have hh := u.mono (endpoint_ok hl (hlr.trans hr) hx h) (endpoint_ok (hl.trans hlr) hr hx h')
  rwa [u.const_mul,u.const_mul] at hh

#print axioms span_ok
end N18.Harmonic.Shield
