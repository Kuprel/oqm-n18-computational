import N18.Majority.Expenses

/-! # Charging at the longitude of the actual response table -/
noncomputable section
namespace N18.Majority
open Mean Wheel Family Real
open Harmonic (H h_pos)

theorem units_sum (a b : ℕ) : units (a+b) = units a+units b := by
  simp only [units,Nat.cast_add,add_div]

theorem units_half (a b : ℕ) : units a+units b ≤ 2*units ((a+b+1)/2) := by
  have k : (a:ℝ)+b ≤ 2*(((a+b+1)/2:ℕ):ℝ) := by
    exact_mod_cast (by omega : a+b ≤ 2*((a+b+1)/2))
  rw [units,units,units,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right k h_pos.le

variable {n : ℕ} [NeZero n] (h : 500 ≤ n) {f : ℝ → ℝ}

theorem onCircle_add (p : Function.Periodic f (2*π)) (r : ℕ) (c : CircleIx n → ℝ) :
    onCircle h (fun θ => f (θ+rotation n r)) c =
    onCircle h f (fun i => c (i-(r:CircleIx n))) := by
  unfold onCircle
  rw [← perm_add (fun i => c (i-(r:CircleIx n))*tube h i f) r]
  simp only [add_sub_cancel_right,tube_add h p]

theorem onCircle_sub (p : Function.Periodic f (2*π)) (r : ℕ) (c : CircleIx n → ℝ) :
    onCircle h (fun θ => f (θ-rotation n r)) c =
    onCircle h f (fun i => c (i+(r:CircleIx n))) := by
  unfold onCircle
  rw [← perm_sub (fun i => c (i+(r:CircleIx n))*tube h i f) r]
  simp only [sub_add_cancel,tube_sub h p]

theorem onCircle_refl (p : Function.Periodic f (2*π)) (c : CircleIx n → ℝ) :
    onCircle h (fun θ => f (-θ)) c = onCircle h f (fun i => c (refl i)) := by
  unfold onCircle
  rw [← perm_refl (fun i => c (refl i)*tube h i f)]
  simp only [refl_refl,tube_refl h p]

theorem periodic_neg (p : Function.Periodic f (2*π)) :
    Function.Periodic (fun t => f (-t)) (2*π) := by
  intro t
  dsimp only
  rw [show -(t+2*π) = -t - 2*π by ring,p.sub_eq]

namespace TraceGrid
variable (l : TraceGrid n) (s : Bool)

def read (s : Bool) (i : CircleIx n) := l.entry (i+opposite n s)

theorem merged (p : Function.Periodic f (2*π)) (hf : UnitRange f) :
    onCircle h (fun θ => f (θ-rotation n l.z.roll)) (fun i => units (l.read s i).a) +
    onCircle h (fun θ => f (θ+rotation n l.z.roll)) (fun i => units (l.read s i).b) ≤
    2 * onCircle h f (fun i => units (l.cost lower (i+opposite n s))) := by
  rw [onCircle_sub h p,onCircle_add h p]
  simp only [onCircle,← (equip (CircleIx n)).add,← (equip (CircleIx n)).mul]
  simp only [equip_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((tube h i).unit hf).1
  rw [read,read,cost,add_right_comm i (l.z.roll:CircleIx n),
    sub_add_eq_add_sub]
  exact units_half ..

variable {l : TraceGrid n}
theorem Valid.paired (a : l.Valid) (p : Function.Periodic f (2*π)) :
    onCircle h (fun θ => f (θ+rotation n l.z.roll)) (fun i => units (l.read s i).i) +
    onCircle h (fun θ => f (-(θ-rotation n l.z.roll))) (fun i => units (l.read s i).j) =
    2 * onCircle h f (fun i => units (l.cost side (i+opposite n s))) := by
  rw [onCircle_add h p,onCircle_sub h (periodic_neg p),onCircle_refl h p,two_mul]
  congr 1
  · apply congrArg (onCircle h f)
    funext i
    rw [read,cost,sub_add_eq_add_sub]
    rfl
  · apply congrArg (onCircle h f)
    funext i
    rw [read,cost,← refl_sub,← refl_opposite,a.reflect]
    simp only [Trace.mirror,sub_add_eq_add_sub,r]

#print axioms merged
#print axioms Valid.paired
end TraceGrid
end N18.Majority
