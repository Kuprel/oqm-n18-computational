import N18.Majority.Neighbors

/-! # Conditioning on the rounded longitude -/
noncomputable section
namespace N18.Majority.Wheel
open Real Mean
open Quadrature (step)
variable {m : ℕ} [NeZero m] (hm : 500 ≤ m)

def tube (hm : 500 ≤ m) (i : CircleIx m) : Mean ℝ :=
  (drift m).bind fun y => (roundAt hm y).map fun j => angle i + y.val - Five.pos (step m) j

theorem tube_eq (i : CircleIx m) (f : ℝ → ℝ) :
    tube hm i f = drift m (fun y => roundAt hm y fun j => f (angle i + y.val - Five.pos (step m) j)) :=
  rfl

theorem tube_refl {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (i : CircleIx m) :
    tube hm (refl i) f = tube hm i (fun t => f (-t)) := by
  rw [tube_eq,tube_eq,← drift_mirror]
  apply Mean.congr
  intro y
  rw [roundAt_rev]
  apply Mean.congr
  intro j
  simp only [angle_refl,mirror,Five.pos_rev]
  rw [show -angle i+2*π + -y.val - -Five.pos (step m) j =
    -(angle i+y.val-Five.pos (step m) j)+2*π by ring,hp]

theorem tube_add {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (i : CircleIx m) (r : ℕ) :
    tube hm (i+(r:CircleIx m)) f = tube hm i (fun t => f (t+rotation m r)) := by
  rw [tube_eq,tube_eq]
  apply Mean.congr
  intro y
  apply Mean.congr
  intro j
  have h := angle_add (periodic_add hp (y.val-Five.pos (step m) j)) i r
  rw [add_sub_assoc, h,show angle i+rotation m r+(y.val-Five.pos (step m) j) =
    angle i+y.val-Five.pos (step m) j+rotation m r by ring]

theorem tube_sub {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (i : CircleIx m) (r : ℕ) :
    tube hm (i-(r:CircleIx m)) f = tube hm i (fun t => f (t-rotation m r)) := by
  rw [tube_eq,tube_eq]
  apply Mean.congr
  intro y
  apply Mean.congr
  intro j
  have h := angle_sub (periodic_add hp (y.val-Five.pos (step m) j)) i r
  rw [add_sub_assoc,h,show angle i-rotation m r+(y.val-Five.pos (step m) j) =
    angle i+y.val-Five.pos (step m) j-rotation m r by ring]

def orbit (m : ℕ) [NeZero m] : Mean (CircleIx m × Offset m) := (equip _).prod (drift m)

theorem orbit_eq (f : CircleIx m × Offset m → ℝ) :
    orbit m f = equip _ (fun i => drift m fun y => f (i,y)) := rfl

def actual (p : CircleIx m × Offset m) := angle p.1 + p.2.val
def rounded (p : CircleIx m × Offset m) (j : Fin 5) := p.1 + hop m j

theorem orbit_actual {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (hb : Limited f) :
    orbit m (fun p => f (actual p)) = longitude f :=
  (decompose m hp hb).symm

theorem condition (f : CircleIx m → ℝ → ℝ) (hp : ∀ i, Function.Periodic (f i) (2*π)) :
    orbit m (fun p => roundAt hm p.2 fun j => f (rounded p j) (actual p)) =
    equip _ (fun i => tube hm i (f i)) := by
  simp only [orbit_eq,tube_eq,actual,rounded]
  rw [← Mean.swap (drift m) (fun i y => roundAt hm y fun j => f (i + hop m j) (angle i+y.val)),
    ← Mean.swap (drift m) (fun i y => roundAt hm y fun j =>
      f i (angle i + y.val - Five.pos (step m) j))]
  apply Mean.congr
  intro y
  rw [← Mean.swap (roundAt hm y) (fun i j => f (i + hop m j) (angle i+y.val)),
    ← Mean.swap (roundAt hm y) (fun i j => f i (angle i + y.val - Five.pos (step m) j))]
  apply Mean.congr
  intro j
  symm
  rw [← Mean.perm (fun i => f i (angle i + y.val - Five.pos (step m) j))
    (Equiv.addRight (hop m j))]
  apply Mean.congr
  intro i
  change f (i+hop m j) (angle (i+hop m j)+y.val-Five.pos (step m) j) = _
  have h := angle_hop (periodic_add (hp (i+hop m j)) (y.val-Five.pos (step m) j)) i j
  rw [add_sub_assoc,h,show angle i + Five.pos (step m) j + (y.val-Five.pos (step m) j) =
    angle i+y.val by ring]

#print axioms condition
end N18.Majority.Wheel
