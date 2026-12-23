import N18.Majority.Sorting

/-!
# The two-offer inequality for an arbitrary periodic test

Reflection can change the allocation between the two one-flip side labels.
Mix the two reflected allocations in equal proportions.
-/
noncomputable section
namespace N18.Majority

theorem outside_faces (f : Token → ℝ) :
    facesOf ((fun _ => 1) - f) = outsideOf f := rfl

theorem mirror_complement {f : Token → ℝ} (e : EvenLabel f) :
    EvenLabel ((fun _ => 1) - f) := fun p => congrArg (1-·) (e p)

def symmetrize (P : Functional Token) : Functional Token :=
  (1/2 : ℝ) • (P + imageOf P reflectLabel)

theorem symmetrize_eq (P : Functional Token) (f : Token → ℝ) :
    symmetrize P f = (P f + P (mirrorTest f))/2 := by
  change 1/2*(P f+P (mirrorTest f)) = _
  ring

theorem symmetrize_fixed (P : Functional Token) {f : Token → ℝ}
    (e : P (mirrorTest f) = P f) : symmetrize P f = P f := by
  rw [symmetrize_eq,e]
  ring

namespace Observation
variable {m n : ℕ} [NeZero n] {a : Design m n} {c s t u : ℝ}
    {o : Corridor a c s} (w : Observation o t u) {f : Token → ℝ}

def chosen (α : Bool) := symmetrize (w.target α)

theorem chosen_pos (α : Bool) (h : UnitRange f) : 0 ≤ w.chosen α f := by
  rw [chosen,symmetrize_eq]
  exact div_nonneg (add_nonneg (w.target_pos _ h)
    (w.target_pos _ (fun _ => h _))) (by norm_num)

theorem chosen_total (f : Token → ℝ) :
    w.chosen true f + w.chosen false f =
      (w.marginalLaw f + w.marginalLaw (mirrorTest f))/2 := by
  simp only [chosen,symmetrize_eq,marginal_eq]
  ring

variable [NeZero m]
theorem even_bound (h : Regular f) (e : EvenLabel f)
    (norm : w.marginalLaw (fun _ => 1) = 1) :
    o.jointLaw (rectangleTest f) ≤ w.marginalLaw f := by
  rw [o.folded e]
  apply w.symmetric_cut (h.admits e)
  · rw [outsideOf,complement_twice]
    exact w.north_lower h.range
  · have k := w.marginal_faces (mirror_complement e)
    rw [outside_faces,map_sub,norm] at k
    rw [← k,sub_sub_cancel]

theorem accepted (h : Regular f) (norm : w.marginalLaw (fun _ => 1) = 1) :
    o.jointLaw (rectangleTest f) ≤ w.chosen true f + w.chosen false f := by
  have k := (o.sort_bound h).trans (add_le_add
    (w.even_bound h.small (even_small f) norm) (w.even_bound h.large (even_large f) norm))
  rw [← map_add,sorted_total,map_add] at k
  rw [w.chosen_total,le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact k

#print axioms accepted
end Observation
end N18.Majority
