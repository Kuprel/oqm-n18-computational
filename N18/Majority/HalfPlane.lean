import N18.Majority.SlotMean
import N18.Majority.SphericalMoment

/-! # The continuous functions used to bound the discontinuous sign response -/
noncomputable section
namespace N18.Majority
open Real

namespace BeamForm
variable (A B : BeamForm)

def variation (z w : ℝ) :=
  (|A.x|+|A.y|)*|radius z - radius w| + |A.z| * |z-w|

theorem val_diff (z w θ : ℝ) : |A.val z θ - A.val w θ| ≤ A.variation z w := by
  unfold val variation
  rw [add_sub_add_comm,add_sub_add_comm,← sub_mul,← sub_mul,← mul_sub,← mul_sub,← mul_sub,add_mul]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  · rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  · rw [abs_mul]

theorem value_mean (A : BeamForm) :
    wholeNorth (fun z θ => |A.val z θ|) = A.length/2 := sphere_abs A.x A.y A.z

theorem clipped_diff (z w θ : ℝ) :
    |max (-A.val z θ) 0 - max (-A.val w θ) 0| ≤ A.variation z w := by
  refine le_trans ?_ (A.val_diff z w θ)
  generalize A.val z θ = x
  generalize A.val w θ = y
  rw [abs_le]
  have h := le_abs_self (x-y)
  have k := neg_le_abs (x-y)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

def bent (r : ℝ) : Test := fun z θ => |B.val z θ - r*max (-A.val z θ) 0|

theorem bent_diff (r z w θ : ℝ) : |A.bent B r z θ - A.bent B r w θ| ≤
    B.variation z w + |r| * A.variation z w := by
  refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub ..).trans (add_le_add (B.val_diff z w θ) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (A.clipped_diff z w θ) (abs_nonneg r)

theorem bent_continuous (r : ℝ) :
    Continuous (fun z => longitude (A.bent B r z)) := by
  apply Metric.continuous_iff.mpr
  intro w ε he
  let f (z : ℝ) := B.variation z w + |r| * A.variation z w
  have hf : Continuous f := by unfold f variation radius;fun_prop
  have hz : f w = 0 := by simp [f,variation]
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp hf w ε he
  refine ⟨δ,hδ,fun z hzw => ?_⟩
  have l := h z hzw
  rw [hz,Real.dist_eq,sub_zero] at l
  rw [Real.dist_eq,← longitude.sub]
  exact (longitude.bound (A.bent_diff B r z w)).trans_lt ((le_abs_self (f z)).trans_lt l)

theorem clipped_continuous :
    Continuous (fun z => longitude (fun θ => max (-A.val z θ) 0)) := by
  apply Metric.continuous_iff.mpr
  intro w ε he
  have hf : Continuous (fun z => A.variation z w) := by unfold variation radius;fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp hf w ε he
  refine ⟨δ,hδ,fun z hzw => ?_⟩
  have l := h z hzw
  rw [show A.variation w w = 0 by simp [variation],Real.dist_eq,sub_zero] at l
  rw [Real.dist_eq,← longitude.sub]
  exact (longitude.bound (A.clipped_diff z w)).trans_lt ((le_abs_self _).trans_lt l)

#print axioms bent_continuous
end BeamForm
end N18.Majority
