import N18.Majority.Optics

/-! # The scale and rounding of each projection -/
noncomputable section
namespace N18.Majority
open Harmonic (H U M Tilt Beam Ray Dir coord prob u_pos h_pos m_pos between_floor
  tiltX tiltY Law)
open Fence (dil)

def limit : ℕ := 10100000000

structure Model.Sane (m : Model) : Prop where
  c : m.bias ≤ M
  order : m.lower ≤ m.upper
  bound : m.upper ≤ U

def Bounded (t : Tilt) := t.t ≤ limit ∧ t.h ≤ limit
structure Band.Sane (z : Band) : Prop where
  height : z.z ≤ 3*U
  order : z.lo ≤ z.hi
  bound : z.hi ≤ limit

def Band.Z (z : Band) : ℝ := (z.z:ℝ)/(3*U)
def Band.Y (z : Band) := coord z.hi
def Band.y (z : Band) := coord z.lo

variable {m : Model} {t : Tilt} {z : Band}

theorem light_valid (hm : m.Sane) (ht : Bounded t) (hz : z.Sane) : (light m t z).Valid := by
  unfold Beam.Valid light
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact (Nat.div_le_div_right (Nat.mul_le_mul_right H
      (Nat.mul_le_mul ht.1 hz.height))).trans (by decide)
  · exact (Nat.div_le_div_right (Nat.mul_le_mul_right 100004
      (Nat.div_le_div_right (Nat.mul_le_mul_right H
      (Nat.mul_le_mul (Nat.mul_le_mul ht.2 hz.bound) hm.bound))))).trans (by decide)
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hz.order) hm.order))))
  · exact (Nat.div_le_div_right (Nat.mul_le_mul_right H
      (Nat.mul_le_mul hz.height hm.c))).trans (by decide)

theorem slope_ticks (t y s : ℕ) :
    let q := t*y*s*H/(U*U*U)*100004/100000
    let x := (H:ℝ)*(coord s*coord t*coord y*dil)
    (q:ℝ) ≤ x ∧ x ≤ (q:ℝ)+3 := by
  have h := between_floor (t*y*s*H) (by decide : 0 < U*U*U)
  have k := between_floor (t*y*s*H/(U*U*U)*100004) (by decide : 0 < 100000)
  dsimp only
  push_cast at h k
  have eq : (H:ℝ)*(coord s*coord t*coord y*dil) =
      ((t:ℝ)*y*s*H/(U*U*U))*(100004/100000) := by unfold coord dil;ring
  rw [eq]
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

theorem light_fits (hm : m.Sane) (ht : Bounded t) (hz : z.Sane) :
    Fits (light m t z) (H*(tiltX t*z.Z)) (H*(m.arc.C*z.Z))
      (H*(m.arc.lower*tiltY t*z.y*dil)) (H*(m.arc.upper*tiltY t*z.Y*dil)) := by
  have hn : (0:ℝ) ≤ dil := by norm_num [dil]
  have hy : 0 ≤ tiltY t := by unfold tiltY;positivity
  have hr : 0 ≤ z.y := by unfold Band.y coord;positivity
  have ht' : tiltY t ≤ 101/100 := by
    apply (div_le_iff₀ u_pos).mpr
    exact (Nat.cast_le (α:=ℝ) |>.mpr ht.2).trans (by norm_num [limit,U])
  have hz' : z.Y ≤ 101/100 := by
    apply (div_le_iff₀ u_pos).mpr
    exact (Nat.cast_le (α:=ℝ) |>.mpr hz.bound).trans (by norm_num [limit,U])
  have h0 : 0 ≤ m.arc.lower := by unfold Law.lower;positivity
  have h1 : m.arc.lower ≤ m.arc.upper :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hm.order) u_pos.le
  have h2 : m.arc.upper ≤ 1 := (div_le_one u_pos).mpr (Nat.cast_le.mpr hm.bound)
  have h3 : z.y ≤ z.Y := Harmonic.coord_mono.monotone hz.order
  refine ⟨light_valid hm ht hz,?_,?_,slope_ticks t.h z.lo m.lower,slope_ticks t.h z.hi m.upper,?_,?_⟩
  · have h := between_floor (t.t*z.z*H) (by decide : 0 < 3*U*U)
    push_cast at h
    rw [show (H:ℝ)*(tiltX t*z.Z)=(t.t:ℝ)*z.z*H/(3*U*U) by unfold tiltX Band.Z;ring]
    exact h
  · have h := between_floor (z.z*m.bias*H) (by decide : 0 < 3*U*M)
    push_cast at h
    rw [show (H:ℝ)*(m.arc.C*z.Z)=(z.z:ℝ)*m.bias*H/(3*U*M) by unfold Law.C Model.arc Harmonic.prob Band.Z;dsimp;ring]
    exact h
  · have e := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h2 ht' hy zero_le_one)
      hz' (hr.trans h3) (by norm_num)) hn
    exact (mul_le_mul_of_nonneg_left e h_pos.le).trans (by norm_num [dil,H])
  · apply mul_le_mul_of_nonneg_left _ h_pos.le
    apply mul_le_mul_of_nonneg_right _ hn
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hy) h3 hr (mul_nonneg (h0.trans h1) hy)

#print axioms light_fits
end N18.Majority
