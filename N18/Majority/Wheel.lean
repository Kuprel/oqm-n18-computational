import N18.Majority.Transfers
import Mathlib.Data.ZMod.Basic

/-! # Finite-circle indices, reflection and the two shifts of a triple -/
noncomputable section
namespace N18.Majority

abbrev CircleIx (m : ℕ) := ZMod (4*m)

namespace Wheel
open Real Compass
open Quadrature (step step_bounds)
variable {m : ℕ}

def refl (i : CircleIx m) : CircleIx m := -i-1
def angle (i : CircleIx m) := node m i.val
def rotation (m r : ℕ) := (r:ℝ)*(2*step m)
def folded (i : CircleIx m) := halfIndex (2*m) i.val

@[simp] theorem refl_refl (i : CircleIx m) : refl (refl i) = i := by
  unfold refl;ring

theorem refl_add (i j : CircleIx m) : refl (i+j) = refl i-j := by unfold refl;ring
theorem refl_sub (i j : CircleIx m) : refl (i-j) = refl i+j := by unfold refl;ring

variable [NeZero m]

theorem val_forward (i : CircleIx m) (k : ℕ) : (i+k).val = forward (2*m) k i.val := by
  have h := ZMod.val_natCast (4*m) (i.val+k)
  rw [Nat.cast_add,ZMod.natCast_zmod_val] at h
  simpa only [forward,show 2*(2*m)=4*m by ring] using h

theorem val_back (i : CircleIx m) {k : ℕ} (hk : k ≤ 4*m) :
    (i-k).val = back (2*m) k i.val := by
  have h := ZMod.val_natCast (4*m) (i.val+4*m-k)
  rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero] at h
  simpa only [back, show 2*(2*m)=4*m by ring] using h

theorem val_refl (i : CircleIx m) : (refl i).val = 4*m-1-i.val := by
  have h := i.val_lt
  have e := ZMod.val_natCast_of_lt (n:=4*m) (show 4*m-1-i.val < 4*m by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,ZMod.natCast_zmod_val,
    show (0:CircleIx m)-1-i = refl i by unfold refl;ring] at e
  exact e

theorem left_or_right (i : CircleIx m) :
    i.val < 2*m ∨ (refl i).val < 2*m := by rw [val_refl];have := i.val_lt;omega

theorem folded_lt (i : CircleIx m) : folded i < 2*m := by
  have h := i.val_lt
  unfold folded halfIndex
  split <;> omega

@[simp] theorem folded_refl (i : CircleIx m) : folded (refl i) = folded i := by
  have h := i.val_lt
  unfold folded halfIndex
  rw [val_refl]
  split <;> split <;> omega

theorem turn_sum (m : ℕ) [NeZero m] : ((4*m:ℕ):ℝ)*(2*step m) = 2*π := by
  have h := (step_bounds (NeZero.pos m)).2.2
  push_cast at h ⊢
  linarith only [h]

theorem angle_refl (i : CircleIx m) : angle (refl i) = -angle i + 2*π := by
  have h := i.val_lt
  unfold angle node
  rw [val_refl,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  linarith only [turn_sum m]

theorem angle_add {α : Type} {f : ℝ → α} (hf : Function.Periodic f (2*π))
    (i : CircleIx m) (k : ℕ) : f (angle (i+(k:CircleIx m))) = f (angle i + rotation m k) := by
  let q := (i.val+k)/(4*m)
  have h : ((i+k).val:ℝ)+((4*m:ℕ):ℝ)*q=(i.val:ℝ)+k := by
    rw [val_forward,forward,show 2*(2*m)=4*m by ring]
    exact_mod_cast Nat.mod_add_div (i.val+k) (4*m)
  have e : angle (i+(k:CircleIx m)) + q • (2*π) = angle i + rotation m k := by
    unfold angle node rotation
    rw [nsmul_eq_mul]
    linear_combination (2*step m)*h - (q:ℝ)*turn_sum m
  rw [← e,(hf.nsmul q)]

theorem angle_sub {α : Type} {f : ℝ → α} (hf : Function.Periodic f (2*π))
    (i : CircleIx m) (k : ℕ) : f (angle (i-(k:CircleIx m))) = f (angle i - rotation m k) := by
  have h : Function.Periodic (fun t => f (t-rotation m k)) (2*π) := by
    intro x
    dsimp only
    rw [add_sub_right_comm,hf]
  simpa only [sub_add_cancel,add_sub_cancel_right] using (angle_add h (i-(k:CircleIx m)) k).symm

theorem folded_angle {α : Type} {f : ℝ → α} (hf : Function.Periodic f (2*π))
    (he : ∀ t, f (-t) = f t) (i : CircleIx m) :
    f (node m (folded i)) = f (angle i) := by
  rcases left_or_right i with h|h
  · rw [folded,halfIndex,if_pos h];rfl
  · rw [← folded_refl i,folded,halfIndex,if_pos h]
    change f (angle (refl i)) = _
    rw [angle_refl,hf,he]

#print axioms angle_add
end Wheel
end N18.Majority
