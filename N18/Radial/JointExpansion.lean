import N18.Radial.JointBudget

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Phase Finset

/-- An upper bound on each coordinate of a table set. -/
def major (A : Set Table) (Y : Slices) : Prop :=
  ∀ (s b : Bool) (q : Node), q.valid = true →
    ∀ i, slices A s b q i ≤ Y s b q i

theorem joint_mono {A : Set Table} {Y : Slices} (h : major A Y) (k : Bool)
    {ps : List Patch} (hp : ps.all Patch.check = true) :
    jointSum k (slices A true true) (slices A) ps ≤ jointSum k (Y true true) Y ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨hu,hv,ha,hb,hc⟩ := q.checks hp.1
    rw [jointSum,jointSum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (ih hp.2)
    refine mul_le_mul (h true true q.u hu i) (sum_le_sum fun j _ => ?_)
      (sum_nonneg fun j _ => ?_) ((coords_nn _ hu i).trans (h true true q.u hu i))
    · exact mul_le_mul_of_nonneg_left (h _ _ q.v hv j) (cell_nn k ha hb hc i j)
    · exact mul_nonneg (cell_nn k ha hb hc i j) (coords_nn _ hv j)

theorem coupled_mono {A : Set Table} {Y : Slices} (h : major A Y)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) {ps : List Patch} (hp : ps.all Patch.check = true) :
    coupled r ps (slices A) ≤ coupled r ps Y := by
  exact add_le_add (mul_le_mul_of_nonneg_left
    (joint_mono h true ((Bool.and_eq_true _ _).mp low_check).1) (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left (joint_mono h false hp) hr.1)

variable {K : Type} [Fintype K] (H : K → Slices) (s : K → ℝ)

def aggregate : Slices := fun a b q i => ∑ x, s x * H x a b q i

theorem Patch.expand_joint (q : Patch) (k : Bool) :
    q.joined k (aggregate H s true true) (aggregate H s) =
      ∑ p : K × K, s p.1 * s p.2 * q.joined k (H p.1 true true) (H p.2) := by
  rw [Fintype.sum_prod_type]
  unfold Patch.joined aggregate
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  ring

theorem expand_jointSum (k : Bool) (ps : List Patch) :
    jointSum k (aggregate H s true true) (aggregate H s) ps =
    ∑ p : K × K, s p.1 * s p.2 * jointSum k (H p.1 true true) (H p.2) ps := by
  induction ps with
  | nil => simp [jointSum]
  | cons q ps ih =>
    simp only [jointSum,mul_add,sum_add_distrib,ih,Patch.expand_joint]

def contribution (r : ℝ) (ps : List Patch) (p : K × K) :=
  blend r (jointSum true (H p.1 true true) (H p.2) lowPairs)
    (jointSum false (H p.1 true true) (H p.2) ps)

theorem expand_coupled (r : ℝ) (ps : List Patch) :
    coupled r ps (aggregate H s) =
      ∑ p : K × K, s p.1 * s p.2 * contribution H r ps p := by
  rw [coupled,expand_jointSum,expand_jointSum]
  simp only [blend,contribution,mul_sum,mul_add,sum_add_distrib,mul_left_comm (1-r),
    mul_left_comm r]

end Offers
end
end N18.Interpolation.LabelLaw.Ball
