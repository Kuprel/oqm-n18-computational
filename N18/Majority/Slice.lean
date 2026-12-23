import N18.Majority.Northern

/-! # A triple at a common height in its two adjacent rows -/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (Dir Mix prob)

def zLow (x : ℝ) := 2*x/3
def zHigh (x : ℝ) := (2+x)/3

def sourceAt (c s t u z θ : ℝ) : Source := ⟨c*z,spin s t u z (radius z) θ⟩

structure Slice {m n : ℕ} (a : Design m n) (x : ℝ) where
  e : Bracket tripleY (TripleLink a.b) a.g.ts 0 x

variable {m n : ℕ} {a : Design m n} {c s t u x z : ℝ}
  {o : Corridor a c s} (w : Observation o t u) (b : Slice a x)

def Design.slice (a : Design m n) (h : 0 ≤ x ∧ x < 1) : Slice a x :=
  ⟨a.routes.south.segment h.1 h.2⟩

theorem near_band {p q r : Band} {k : Mix} {b : Budget} (hp : Enclosure p) (hq : Enclosure q)
    (h : p.next q = true) (he : close b p q = true) (hz : k.avg p.Z q.Z = z)
    (e : r=p ∨ r=q) : Nearby b z (radius z) r := by
  have eu := radius_unit (hz ▸ k.lower p.nonneg q.nonneg : 0 ≤ z)
    (hz ▸ k.upper hp.ok.unit hq.ok.unit)
  obtain ⟨f⟩ := radius_exists hp hq h k hz (radius_pos z) eu
  have hr : Enclosure r := by rcases e with rfl|rfl <;> assumption
  exact ⟨hr,radius_pos z,radius_le z,fun _ j => spread_bound hp h he hz f e j⟩

namespace Slice

def roll := b.e.p.roll
def angle := rotation n b.roll

theorem left : b.e.p.Ok := a.routes.southOk b.e.left
theorem right : b.e.q.Ok := a.routes.southOk b.e.right

theorem bottom : b.e.u.avg b.e.p.low.Z b.e.q.low.Z = zLow x := by
  rw [b.left.l,b.right.l,zLow,div_eq_mul_inv,div_eq_mul_inv,b.e.u.mul,
    b.e.u.const_mul,b.e.blend,div_eq_mul_inv]

theorem top : b.e.u.avg b.e.p.high.Z b.e.q.high.Z = zHigh x := by
  rw [b.left.r,b.right.r,zHigh,div_eq_mul_inv,div_eq_mul_inv,b.e.u.mul,
    b.e.u.add,b.e.u.same,b.e.blend,div_eq_mul_inv]

variable {b} {p : Triple}
theorem low_near (h : p=b.e.p ∨ p=b.e.q) :
    Nearby a.b (zLow x) (radius (zLow x)) p.low :=
  near_band b.left.low b.right.low b.e.link.first b.e.link.near b.bottom
    (h.imp (congrArg Triple.low) (congrArg Triple.low))

theorem high_near (h : p=b.e.p ∨ p=b.e.q) :
    Nearby a.b (zHigh x) (radius (zHigh x)) p.high :=
  near_band b.left.high b.right.high b.e.link.last b.e.link.far b.top
    (h.imp (congrArg Triple.high) (congrArg Triple.high))

theorem same_roll (h : p=b.e.p ∨ p=b.e.q) : p.roll = b.roll := by
  rcases h with rfl|rfl
  · rfl
  · exact b.e.link.roll.symm

theorem mem (h : p=b.e.p ∨ p=b.e.q) : p ∈ a.g.ts := by
  rcases h with rfl|rfl
  · exact b.e.left
  · exact b.e.right

variable [NeZero n] {v : Vertex} {d : Dir} (b)
def read (_b : Slice a x) (v : Vertex) (d : Dir) (p : Triple) (q : CircleIx n × Offset n) (i : Fin 5) :=
  (a.traceAt v d p).read d.flip (rounded q i)

theorem safe (hw : w.corner v d) (h : p=b.e.p ∨ p=b.e.q)
    (q : CircleIx n × Offset n) (i : Fin 5) :
    FitsSources (sourceAt c s t u (zLow x) (actual q - b.angle))
      (sourceAt c s t u (zLow x) (actual q + b.angle))
      (sourceAt c s t u (zHigh x) (actual q)) (b.read v d p q i) := by
  have B := w.at_corner hw
  have M := B.model
  have A : Setting a.g a.b c s t u (a.traceAt v d p).v.law d :=
    ⟨B.budget,⟨M.law,⟨M.sane.c,M.sane.order,M.sane.bound⟩,M.c0,M.c1,M.low,M.high,
      fun h => M.error h⟩,B.tilt,B.c0,B.c1,B.cs,B.s0,B.s1,B.tv,B.dc,B.dt⟩
  have H := (rounded_near q i).trans
    (a.b.turn_le a.routes.expense a.hn (Compass.shape a.south).2.2)
  have k := rounded_bearing q i d.flip
  have R := same_roll h
  refine (a.traceValid v d (mem h)).safe (g:=a.g) (d:=d) rfl _ ?_ ?_ ?_
  · refine covers A (low_near h) (localPoint a.south (k.sub p.roll) ?_)
    rw [R,angle,sub_sub_sub_cancel_right]
    exact H
  · refine covers A (low_near h) (localPoint a.south (k.add p.roll) ?_)
    rw [R,angle,add_sub_add_right_eq_sub]
    exact H
  · exact covers A (high_near h) (localPoint a.south k H)

#print axioms safe
end Slice
end N18.Majority
