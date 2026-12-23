import N18.Majority.Offset
import Mathlib.Data.Fin.Rev

/-! # Rounding a longitude to one of five nearby nodes -/
noncomputable section
namespace N18.Majority
namespace Five
open Real

theorem weight_rev (a y : ℝ) (j : Fin 5) : weight a (-y) j.rev = weight a y j := by
  have e (x : ℝ) := expect_flip (r₁ a) (r₂ a) x a a (cos a) (cos (3*a))
  have h (x : ℝ) := expect_flip (r₁ a) (r₂ a) x 0 a (cos (4*a)) (cos a)
  have k := expect_flip (r₁ a) (r₂ a) y 0 0 (cos (2*a)) (cos (4*a))
  simp only [neg_zero] at h k
  simp only [weight,goal,test_vector,diag]
  fin_cases j <;> simp [Fin.rev,e,h,k]

theorem pos_rev (a : ℝ) (j : Fin 5) : pos a j.rev = -pos a j := by
  fin_cases j <;> simp [Fin.rev,pos]

end Five
namespace Wheel
open Real Mean Compass
open Quadrature (step)
variable {m : ℕ}

def hop (m : ℕ) (j : Fin 5) : CircleIx m := (j.val:CircleIx m) - ((2:ℕ):CircleIx m)

theorem pos_delta (m : ℕ) (j : Fin 5) :
    Five.pos (step m) j = rotation m j.val - rotation m 2 := by
  fin_cases j <;> norm_num [Five.pos,rotation] <;> ring

theorem near (y : Offset m) (j : Fin 5) : |y.val - Five.pos (step m) j| ≤ 5*step m := by
  obtain ⟨a,b⟩ := abs_le.mp y.property
  have h : 0 ≤ step m := (abs_nonneg _).trans y.property
  fin_cases j <;> norm_num [Five.pos] <;>
    rw [abs_le] <;> constructor <;> linarith only [a,b,h]

theorem angle_hop [NeZero m] {α : Type} {f : ℝ → α} (hf : Function.Periodic f (2*π))
    (i : CircleIx m) (j : Fin 5) : f (angle (i+hop m j)) = f (angle i + Five.pos (step m) j) := by
  rw [hop,← add_sub_assoc,angle_sub hf,pos_delta,sub_eq_add_neg,sub_eq_add_neg,← add_assoc]
  exact angle_add (periodic_add hf (-rotation m 2)) _ _

variable (hm : 500 ≤ m)

def roundAt (hm : 500 ≤ m) (y : Offset m) : Mean (Fin 5) :=
  finite (Five.weight (step m) y.val) (Five.weight_nn (range_good hm) y.property)
    (Five.total (range_good hm) _)

theorem roundAt_eq (y : Offset m) (f : Fin 5 → ℝ) :
    roundAt hm y f = ∑ j, Five.weight (step m) y.val j * f j := rfl

theorem roundAt_rev (y : Offset m) (f : Fin 5 → ℝ) :
    roundAt hm (mirror y) f = roundAt hm y (fun j => f j.rev) := by
  rw [roundAt_eq,roundAt_eq,← Equiv.sum_comp Fin.revPerm
    (fun j => Five.weight (step m) (mirror y).val j * f j)]
  apply Fintype.sum_congr
  intro j
  change Five.weight (step m) (-y.val) j.rev * f j.rev = _
  rw [Five.weight_rev]

theorem roundAt_X (y : Offset m) (z : ℝ) :
    roundAt hm y (fun j => X (step m) (z+Five.pos (step m) j)) = cos (z+y.val)/Fence.dil :=
  weighted_X hm y.val z

theorem roundAt_Y (y : Offset m) (z : ℝ) :
    roundAt hm y (fun j => Y (step m) (z+Five.pos (step m) j)) = cos (2*(z+y.val))/Fence.dil :=
  weighted_Y hm y.val z

#print axioms roundAt_rev
end Wheel
end N18.Majority
