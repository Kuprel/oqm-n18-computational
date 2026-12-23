import N18.Majority.Families

/-! # Bounds on all the grid charges -/
noncomputable section
namespace N18.Majority
open Wheel Family
open Harmonic (H Ray Tilt)

def SymmetricShare {m : ℕ} (full : Bool) (u : CircleIx m → ℝ) :=
  UnitRange u ∧ (full = false → ∀ i, u (refl i) = u i)

variable {m : ℕ} [NeZero m]

theorem north_ok {rs : List Ray} {v : Model} {t : Tilt} {p : North} {u : CircleIx m → ℝ}
    (a : Compass.aligned m rs = true) (h : 0 < p.h.span)
    (hv : v.Sane) (ht : Bounded t) (hz : p.b.Sane) (he : SymmetricShare false u) :
    (northScan v t p rs u).Ok := by
  refine ⟨a,h,fun i => ?_,he.1,fun _ i => ?_,he.2⟩
  · exact amountFor_le (light_valid hv ht hz) (ray_checked a i).1 false
  · simp only [fee_north,raw,folded_refl]

namespace TraceGrid
structure Sound (l : TraceGrid m) : Prop extends l.Valid where
  sane : l.v.law.Sane
  bounded : Bounded l.t
  geom : l.z.Ok
  aligned : Compass.aligned m l.rs = true
  span : ∀ k : Family, 0 < (k.hat l.z).span

variable {l : TraceGrid m} (h : l.Sound)
include h

theorem Sound.fees (i : CircleIx m) :
    let a := l.entry i
    a.a ≤ 5*H ∧ a.b ≤ 5*H ∧ a.c ≤ 5*H ∧ a.total ≤ 12*H ∧ a.i ≤ 5*H ∧ a.k ≤ 5*H := by
  have hl (j : CircleIx m) : (l.low j).cost.toNat ≤ 5*H :=
    reply_le (light_valid h.sane h.bounded h.geom.low.ok) (ray_checked h.aligned j).1
  have hh : (l.high i).cost.toNat ≤ 5*H :=
    reply_le (light_valid h.sane h.bounded h.geom.high.ok) (ray_checked h.aligned i).1
  have ha := hl (i-l.r)
  have hb := hl (i+l.r)
  obtain ⟨d,e,f⟩ := h.toValid.fit i
  dsimp only [Trace.total]
  omega

theorem Sound.cap (k : Family) (i : CircleIx m) : l.cost k i ≤ 12*H := by
  have ha := h.fees (i+l.r)
  have hb := h.fees (i-l.r)
  have hc := h.fees i
  dsimp only at ha hb hc
  cases k <;> simp only [cost] <;> omega

theorem Sound.ok (k : Family) {u : CircleIx m → ℝ} (he : SymmetricShare k.full u) :
    (l.scan k u).Ok := by
  refine ⟨h.aligned,h.span k,fun i => ?_,he.1,fun hf i => ?_,he.2⟩
  · rw [h.toValid.price]
    exact h.cap k i
  · rw [h.toValid.price,h.toValid.price,h.toValid.even hf]

#print axioms Sound.ok
end TraceGrid
end N18.Majority
