import N18.Harmonic.Envelope
import Mathlib.Tactic.FinCases

/-!
# Interpreting each term of the small-cut sum
-/
noncomputable section
namespace N18.Harmonic.Tiny

def plane (p : Poly) (x y : ℝ) : ℝ := p.a + p.b*x + p.c*y

theorem curve_bound (q : Curve) (p : Poly) (r : Ray) (hq : q.check r = true) :
    (p.a * U + p.b * X r + p.c * Y r) * (U:ℤ)*U ≤ (upper q p).eval (X r) := by
  change decide (_ ∧ _) = true at hq
  obtain ⟨a,b⟩ := of_decide_eq_true hq
  simp only [upper,Poly.eval,Int.natCast_mul]
  rcases le_total 0 p.c with h|h
  · rw [Int.natCast_natAbs,abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left b h]
  · rw [Int.natCast_natAbs,abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_left a h]

theorem bound_real (q : Curve) (p : Poly) (r : Ray) (hq : q.check r = true) :
    (U:ℝ)^3 * plane p r.X r.Y ≤ ((upper q p).eval (X r) : ℝ) := by
  refine le_trans (b := (((p.a * U + p.b * X r + p.c * Y r) * (U:ℤ)*U:ℤ):ℝ)) ?_
    (by exact_mod_cast curve_bound q p r hq)
  unfold plane Ray.X Ray.Y unitCoord X Y
  push_cast
  rw [u_val]
  exact le_of_eq (by ring)

theorem span_scale (z : Lat) :
    ((L / (z.span:ℤ):ℤ):ℝ) = (L:ℝ) / z.span := by
  obtain ⟨j,_,_,_,_⟩ := z
  fin_cases j <;> norm_num [Lat.span,knot,knots,L,Vector.get]

theorem interp_real (p : Offer) (z : Lat) (x y : ℝ) :
    plane (interp p z) x y = (L:ℝ) * ∑ k, plane (p k) x y * z.hat k := by
  rw [z.hat_eval]
  unfold plane interp Lat.l Lat.r
  dsimp only
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,span_scale]
  ring



theorem fixed_real (b : Beam) (r : Ray) (s : Bool) :
    (fixed b (X r) s : ℝ) = (U:ℝ)*H*price s b r.X := by
  have h : (height (lines b) (X r) : ℝ) = (U:ℝ) * max 0 (b.top r.X + 2 - b.l) := by
    simp only [height,lines,Mono.eval,Int.cast_max,Int.cast_zero,Int.cast_add,Int.cast_mul,
      Int.cast_neg,Int.cast_natCast,Int.cast_ofNat,Beam.top,sub_eq_add_neg,
      ← max_add_add_right,mul_max_of_nonneg _ _ u_pos.le,mul_zero,Ray.X,unitCoord,X]
    rw [u_val]
    rw [max_assoc,max_assoc, max_assoc (a:= (10000000000:ℝ)*_)]
    rw [max_comm _ ((10000000000:ℝ)*(_ + _ + _))]
    ring_nf
  unfold fixed price
  cases s <;> simp only [rise,Bool.false_eq_true,↓reduceIte,Int.cast_mul,Int.cast_add,
    Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_natCast,h] <;> rw [u_val,h_val] <;> ring


end N18.Harmonic.Tiny
