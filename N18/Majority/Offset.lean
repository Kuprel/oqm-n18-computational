import N18.Majority.Bearing
import N18.Majority.KernelMean

/-! # Separating a uniform longitude into a grid index and a symmetric remainder -/
noncomputable section
namespace N18.Majority.Wheel
open Real Mean
open Quadrature (step step_bounds)

abbrev Offset (m : ℕ) := {y : ℝ // |y| ≤ step m}

variable {m : ℕ}

def mirror (y : Offset m) : Offset m := ⟨-y.val,by rw [abs_neg];exact y.property⟩

@[simp] theorem mirror_mirror (y : Offset m) : mirror (mirror y) = y :=
  Subtype.ext (neg_neg y.val)

variable [NeZero m]

def offset (m : ℕ) [NeZero m] (t : ℝ) : Offset m :=
  ⟨t - ⌊(t+step m)/(2*step m)⌋ • (2*step m),by
    have hd := (step_bounds (NeZero.pos m)).1
    have a := (le_div_iff₀ (by positivity : 0 < 2*step m)).mp
      (Int.floor_le ((t+step m)/(2*step m)))
    have b := (div_lt_iff₀ (by positivity : 0 < 2*step m)).mp
      (Int.lt_floor_add_one ((t+step m)/(2*step m)))
    rw [zsmul_eq_mul,abs_le]
    constructor <;> linarith only [a,b]⟩

def drift (m : ℕ) [NeZero m] : Mean (Offset m) :=
  (longitude.map (offset m)).blend (longitude.map (fun t => mirror (offset m t)))

theorem drift_mirror (f : Offset m → ℝ) :
    drift m (fun y => f (mirror y)) = drift m f := by
  simp only [drift,blend_eq,map_eq,mirror_mirror]
  rw [add_comm]

theorem drift_eq {f : ℝ → ℝ} (hp : Function.Periodic f (2*step m)) :
    drift m (fun y => f y.val) = longitude f := by
  have e (t : ℝ) : f (offset m t).val = f t := hp.sub_zsmul_eq _
  have e' (t : ℝ) : f (mirror (offset m t)).val = f (-t) := by
    unfold mirror offset
    dsimp only
    rw [neg_sub',sub_neg_eq_add,hp.zsmul _]
  simp only [drift,blend_eq,map_eq,e,e',phase_reflect]
  ring

theorem periodic_add {α : Type} {f : ℝ → α} (hp : Function.Periodic f (2*π)) (b : ℝ) :
    Function.Periodic (fun t => f (t+b)) (2*π) := by
  intro t
  dsimp only
  rw [add_right_comm,hp]

theorem grid_periodic {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) :
    Function.Periodic (fun t => equip (CircleIx m) fun i => f (angle i+t)) (2*step m) := by
  intro t
  dsimp only
  refine Eq.trans ?_ (perm (fun i : CircleIx m => f (angle i+t)) (Equiv.addRight 1))
  apply (equip (CircleIx m)).congr
  intro i
  have h := angle_add (periodic_add hp t) i 1
  simp only [rotation,Nat.cast_one,one_mul] at h
  exact (congrArg f (by ring : angle i + (t+2*step m) = angle i + 2*step m+t)).trans h.symm

theorem decompose (m : ℕ) [NeZero m] {f : ℝ → ℝ}
    (hp : Function.Periodic f (2*π)) (hb : Limited f) :
    longitude f = equip (CircleIx m) (fun i => drift m fun y => f (angle i+y.val)) := by
  rw [← Mean.swap (drift m) (fun (i : CircleIx m) y => f (angle i+y.val)),
    drift_eq (grid_periodic (m:=m) hp), Mean.swap longitude (fun (i : CircleIx m) t => f (angle i+t))]
  symm
  refine Eq.trans ?_ ((equip (CircleIx m)).fixed (longitude f))
  apply Mean.congr
  intro i
  exact (longitude.congr fun t => congrArg f (add_comm (angle i) t)).trans (phase_shift hb _)

#print axioms decompose
end N18.Majority.Wheel
