import N18.Majority.OfferedFrameGeometry
import N18.Majority.OfferedMenus
import N18.Majority.Coverage

/-!
# Returning from the standard frame to the actual measurement settings

Bob uses the same law of offered tables at every setting. The angle of
Alice's frame enters the proof by turning her target law. A simultaneous
rotation of the two offers preserves their joint law.
-/
noncomputable section
namespace N18.Majority

namespace OfferedFrame
open Harmonic (Axis axis_exists tilt_spans)
open Real (cos sin)

variable {m n : ℕ} {a : Design m n} {p : ℝ} {u : Direction}
    {o : Corridor a (bias p) (scale p)}

structure Frame (o : Corridor a (bias p) (scale p)) (u : Direction) where
  axis : Axis u
  δ : ℝ
  hc : cos δ = axis.A.a
  hs : sin δ = axis.A.b
  view : Observation o |u.z| axis.h

theorem exists_frame (o : Corridor a (bias p) (scale p)) (u : Direction) :
    Nonempty (Frame o u) := by
  obtain ⟨D⟩ := axis_exists u
  obtain ⟨δ,hc,hs⟩ := phase D.A
  obtain ⟨t⟩ := tilt_spans a.routes.path (abs_nonneg u.z) D.pos D.unit
  exact ⟨⟨D,δ,hc,hs,⟨t,abs_nonneg u.z,D.pos,D.unit⟩⟩⟩

theorem turn_regular {f : Token → ℝ} (h : Regular f) (δ : ℝ) :
    Regular (fun r => f (rotateLabel δ r)) :=
  ⟨fun _ => h.range _,fun k x => Wheel.periodic_add (h.periodic k x) δ⟩

theorem turn_rectangle (f : Token → ℝ) (δ : ℝ) :
    (fun r => rectangleTest f (turnBoth δ r)) =
      rectangleTest (fun t => f (rotateLabel δ t)) := rfl

namespace Frame
variable [NeZero n] (r : Frame o u)

/-- Distribution of a selected label for Alice's physical outcome. -/
def alloc (α : Bool) : Functional Token :=
  imageOf (r.view.chosen (code u α)) (rotateLabel r.δ)

theorem alloc_eq (α : Bool) (f : Token → ℝ) :
    r.alloc α f = r.view.chosen (code u α) (fun t => f (rotateLabel r.δ t)) := rfl

theorem alloc_pos (α : Bool) (f : Token → ℝ) (hf : UnitRange f) : 0 ≤ r.alloc α f :=
  r.view.chosen_pos (code u α) (f:=fun t => f (rotateLabel r.δ t)) (fun _ => hf _)

theorem alloc_sum (f : Token → ℝ) :
    r.alloc true f + r.alloc false f =
      r.view.chosen true (fun t => f (rotateLabel r.δ t)) +
      r.view.chosen false (fun t => f (rotateLabel r.δ t)) :=
  code_sum u (fun α => r.view.chosen α (fun t => f (rotateLabel r.δ t)))

variable (hp : 1/2 < p) (hq : p < 1)
    (moment : ∀ (A B : BeamForm) (β : Bool), B.length = 1 →
      marginals A B β = (A.length + sign β * A.inner B)/4)
include hp hq moment

theorem alloc_law (v : Direction) (α β : Bool) :
    r.alloc α (fun t => hit (a.answer t v) β) = born p u v α β := by
  rw [r.alloc_eq,r.view.reply_identity]
  change (marginals (beam r.axis p α) (bobForm v r.δ) β +
      marginals (beam r.axis p α) (bobForm v r.δ).flipped β)/2 = _
  rw [moment _ _ _ (bob_length _ _),
    moment _ _ _ ((flipped_length _).trans (bob_length _ _)),
    beam_flip,beam_length _ _ _ hp hq r.hc r.hs,beam_inner _ _ _ r.hc r.hs]
  unfold born den bias
  ring

theorem alloc_prior (α : Bool) : r.alloc α (fun _ => 1) = prior p u α := by
  have e : (fun t => hit (a.answer t u) false) + (fun t => hit (a.answer t u) true) =
      fun _ => (1 : ℝ) := by
    funext t
    simp only [Pi.add_apply]
    cases a.answer t u <;> simp [hit]
  rw [← e,map_add,r.alloc_law hp hq moment,r.alloc_law hp hq moment,born_two hp hq]

theorem alloc_one : r.alloc true (fun _ => 1) + r.alloc false (fun _ => 1) = 1 := by
  rw [r.alloc_prior hp hq moment,r.alloc_prior hp hq moment,prior_add]

theorem view_one : r.view.marginalLaw (fun _ => 1) = 1 := by
  have h := r.alloc_one hp hq moment
  rw [r.alloc_sum,r.view.chosen_total] at h
  change (r.view.marginalLaw (fun _ => 1) + r.view.marginalLaw (fun _ => 1))/2 = 1 at h
  linarith only [h]

theorem alloc_cut [NeZero m] (f : Token → ℝ) (hf : Regular f) :
    o.jointLaw (rectangleTest f) ≤ r.alloc true f + r.alloc false f := by
  rw [r.alloc_sum,← o.shift hf.rectangle r.δ,turn_rectangle]
  exact r.view.accepted (turn_regular hf r.δ) (r.view_one hp hq moment)

end Frame
end OfferedFrame

theorem Sector.of_moments {p : ℝ} (h : Sector (bias p) (scale p))
    (hp : 1/2 < p) (hq : p < 1)
    (moment : ∀ (A B : BeamForm) (β : Bool), B.length = 1 →
      marginals A B β = (A.length + sign β * A.inner B)/4) : OneBit p := by
  obtain ⟨m,n,a,⟨o⟩⟩ := h
  have : NeZero m := ⟨by have := a.hm; omega⟩
  have : NeZero n := ⟨by have := a.hn; omega⟩
  let r (u : Direction) := Classical.choice (OfferedFrame.exists_frame o u)
  exact Protocol.oneBit {
    pair := o.jointLaw
    reply := a.answer
    mass := fun u => (r u).alloc
    positive := o.positive
    norm := o.normalized
    periodic := a.answer_periodic
    pos := fun u => (r u).alloc_pos
    one := fun u => (r u).alloc_one hp hq moment
    forced := fun u => (r u).alloc_cut hp hq moment
    law := fun u => (r u).alloc_law hp hq moment
  }

#print axioms Sector.of_moments
end N18.Majority
