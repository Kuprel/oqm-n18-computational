import N18.Majority.Interpolation

/-! # A physical quote is no larger than the fully interpolated charge -/
noncomputable section
namespace N18.Majority
open Wheel Real
open Harmonic (Dir Through Mix Ray quoteAt quote_mixed)

def radius (z : ℝ) := √(1-z^2)
theorem radius_pos (z : ℝ) : 0 ≤ radius z := sqrt_nonneg _
theorem radius_unit {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : z^2+(radius z)^2 = 1 := by
  rw [radius,sq_sqrt (by nlinarith),add_sub_cancel]

def latitude (j : Bool) (c s t u z θ : ℝ) :=
  quoteAt j (c*z) (spin s t u z (radius z) θ)

variable {m n l : ℕ} {a : Design m n} {c s t u : ℝ} {o : Corridor a c s} (w : Observation o t u)
  [NeZero l] {hl : 500 ≤ l} {p : CircleIx l × Offset l} {i : Fin 5 → CircleIx l}
  {θ : ℝ} {rs : List Ray} {b : Band} {y z : ℝ}

def averagedToll (hl : 500 ≤ l) (p : CircleIx l × Offset l) (i : Fin 5 → CircleIx l)
    (j : Bool) (rs : List Ray) (b : Band) (v : Vertex) (d : Dir) :=
  roundAt hl p.2 fun k => toll j rs b v.law d (i k)

namespace Observation
theorem tilt_upper (h : MatchesAngle hl p i θ) (hs : Compass.aligned l rs = true)
    {v : Vertex} (hv : v.law.Sane) (hb : b.Sane) {r : ℝ}
    (hr : v.law.arc.lower ≤ r ∧ r ≤ v.law.arc.upper)
    (hy : b.y ≤ y ∧ y ≤ b.Y) (j : Bool) :
    quoteAt j (v.law.arc.C*b.Z) (spin r t u b.Z y θ) ≤
      w.tilt.u.avg (averagedToll hl p i j rs b v w.tilt.p)
        (averagedToll hl p i j rs b v w.tilt.q) := by
  have hp := (inclined (List.all_eq_true.mp a.routes.incl _ w.tilt.pair.mem.1)).1
  have hq := (inclined (List.all_eq_true.mp a.routes.incl _ w.tilt.pair.mem.2)).1
  refine le_trans ?_ (w.tilt.u.mono (h.estimate hs hv hp hb hr hy j) (h.estimate hs hv hq hb hr hy j))
  refine le_trans ?_ (quote_mixed ..)
  rw [w.tilt.u.same,spin,spin,spin,w.tilt.u.add,w.tilt.u.mul,w.tilt.u.mul,w.tilt.u.mul,
    w.tilt.u.const_mul,w.tilt.t_eq,w.tilt.h_eq]
  unfold quoteAt
  apply add_le_add_left
  apply max_le_max le_rfl
  rw [show w.tilt.r*t*b.Z+r*(w.tilt.r*u)*y*cos θ =
      w.tilt.r*(t*b.Z+r*u*y*cos θ) by ring,abs_mul,abs_of_pos (zero_lt_one.trans_le w.tilt.ge)]
  exact le_mul_of_one_le_left (abs_nonneg _) w.tilt.ge

theorem bias_upper (h : MatchesAngle hl p i θ) (hs : Compass.aligned l rs = true)
    (hb : b.Sane) (hy : b.y ≤ y ∧ y ≤ b.Y) (j : Bool) :
    quoteAt j (c*b.Z) (spin s t u b.Z y θ) ≤ w.avg (averagedToll hl p i j rs b) := by
  refine le_trans ?_ (o.mix.u.mono
    (w.tilt_upper (v:=o.l) h hs o.left.accurate.sane hb o.mix.left hy j)
    (w.tilt_upper (v:=o.r) h hs o.right.accurate.sane hb o.mix.right hy j))
  refine le_trans (le_of_eq ?_) (quote_mixed ..)
  rw [o.mix.u.mul,o.mix.c_eq,spin,spin,spin,o.mix.u.add,o.mix.u.same,
    o.mix.u.mul,o.mix.u.mul,o.mix.u.mul,o.mix.s_eq]

theorem latitude_upper (h : MatchesAngle hl p i θ) (hs : Compass.aligned l rs = true)
    {d : Band} (hb : Enclosure b) (hd : Enclosure d) (he : b.next d = true) (k : Mix)
    (hz : k.avg b.Z d.Z = z) (j : Bool) :
    latitude j c s t u z θ ≤ w.avg (fun v x => k.avg (averagedToll hl p i j rs b v x)
      (averagedToll hl p i j rs d v x)) := by
  have eu := radius_unit (hz ▸ k.lower b.nonneg d.nonneg : 0 ≤ z)
    (hz ▸ k.upper hb.ok.unit hd.ok.unit)
  obtain ⟨q⟩ := radius_exists hb hd he k hz (radius_pos z) eu
  rw [w.combine]
  refine le_trans ?_ (k.mono (w.bias_upper h hs hb.ok q.left j) (w.bias_upper h hs hd.ok q.right j))
  refine le_trans (le_of_eq ?_) (quote_mixed ..)
  simp only [latitude,spin,k.const_mul,k.add,k.mul,hz,q.eq]

#print axioms latitude_upper
end Observation
end N18.Majority
