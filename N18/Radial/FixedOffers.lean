import N18.Radial.PairData
import N18.Radial.ModelCriterion
import N18.Projective

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

def left : Pair → ℝ := density true lowPairs
def right : Pair → ℝ := density false highPairs
def plan (p : ℝ) (x : Pair) := blend (interpolation p) (left x) (right x)

theorem left_law : normalized left := of_check true low_check
theorem right_law : normalized right := of_check false high_check

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)

include h hq in
theorem plan_law : normalized (plan p) := by
  obtain ⟨a,b,c⟩ := left_law
  obtain ⟨d,e,f⟩ := right_law
  obtain ⟨hx,hy⟩ := parameter_bounds h hq
  refine ⟨(a.const_mul (1-interpolation p)).add (d.const_mul (interpolation p)),?_,?_⟩
  · filter_upwards [b,e] with x hx' hy'
    exact blend_nonneg hx hy hx' hy'
  · unfold plan blend
    rw [integral_add (a.const_mul _) (d.const_mul _),integral_const_mul,integral_const_mul,c,f]
    ring

include h hq in
theorem demand_law (u : Direction) :
    (∫ x, demand h (lt_of_le_of_lt hq (by norm_num : (53/100:ℝ) < 1)) u x ∂tableLaw) = 1 :=
  Ball.normalized h _ hq u

/-- This is the remaining inequality on measurable sets for the fixed
pair law and the three verified preparation profiles. -/
def Cuts (h : 1/2 ≤ p) (hq : p ≤ 53/100) : Prop :=
  ∀ u, ∀ A : Set Table, MeasurableSet A →
    (∫ x in A ×ˢ A, plan p x ∂reference) ≤
    ∫ x in A, demand h (lt_of_le_of_lt hq (by norm_num : (53/100:ℝ) < 1)) u x ∂tableLaw

theorem spin_of_cuts (hc : Cuts h hq) : OneBit p :=
  criterion h (by linarith) hq left right left_law.1 right_law.1
    left_law.2.1 right_law.2.1 left_law.2.2 right_law.2.2 hc

theorem projective_of_cuts (hc : Cuts h hq) : Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) (by linarith) (spin_of_cuts h hq hc)

end Offers

end
end N18.Interpolation.LabelLaw.Ball
