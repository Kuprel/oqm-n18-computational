import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for functions used in finite-menu averages

There are no regularity assumptions on cuts of the table space. We use
a positive invariant mean on bounded functions. Ordinary linear identities
are convenient even before bounds are supplied, so we extend the linear
functional algebraically. Order and invariance are used only on bounded
functions.
-/
noncomputable section
namespace N18.Majority

def Limited {α : Type} (f : α → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

namespace Limited
variable {α β : Type} {f g : α → ℝ}
theorem const (c : ℝ) : Limited (fun _ : α => c) := ⟨|c|,fun _ => le_rfl⟩

theorem range {a b : ℝ} (h : ∀ x, a ≤ f x ∧ f x ≤ b) : Limited f := by
  refine ⟨max (-a) b,fun x => abs_le.mpr ⟨?_,(h x).2.trans (le_max_right ..)⟩⟩
  linarith only [le_max_left (-a) b,(h x).1]

theorem add (a : Limited f) (b : Limited g) : Limited (fun x => f x+g x) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨s+t,fun x => (abs_add_le ..).trans (add_le_add (hs x) (ht x))⟩

theorem sub (a : Limited f) (b : Limited g) : Limited (fun x => f x-g x) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨s+t,fun x => (abs_sub ..).trans (add_le_add (hs x) (ht x))⟩

theorem mul (a : Limited f) (b : Limited g) : Limited (fun x => f x*g x) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  refine ⟨s*t,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hs x) (ht x) (abs_nonneg _) ((abs_nonneg _).trans (hs x))

theorem pre (a : Limited f) (p : β → α) : Limited (fun x => f (p x)) := by
  obtain ⟨s,hs⟩ := a
  exact ⟨s,fun x => hs _⟩

theorem sum (s : Finset β) (w : β → α → ℝ) (h : ∀ i ∈ s, Limited (w i)) :
    Limited (fun x => ∑ i ∈ s, w i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α:=α) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Limited

namespace Means

abbrev Space := ℝ → ℝ
def bounded : Submodule ℝ Space where
  carrier := {f | Limited f}
  zero_mem' := Limited.const 0
  add_mem' := fun {x y} (h : Limited x) (k : Limited y) => h.add k
  smul_mem' := fun a {x} (h : Limited x) => (Limited.const a).mul h

/-- Nonnegative after summing some finite collection of translates. -/
def EventuallyPositive (f : Space) :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → ℝ),
    ∀ x, 0 ≤ ∑ i, f (x+a i)

theorem ep_of_nonneg {f : Space} (h : ∀ x, 0 ≤ f x) : EventuallyPositive f := by
  refine ⟨Unit,inferInstance,inferInstance,fun _ => 0,?_⟩
  simpa using h

theorem ep_add {f g : Space} (h : EventuallyPositive f) (k : EventuallyPositive g) :
    EventuallyPositive (f+g) := by
  obtain ⟨ι,t,n,a,ha⟩ := h
  obtain ⟨κ,u,m,b,hb⟩ := k
  refine ⟨ι × κ,inferInstance,inferInstance,fun i => a i.1+b i.2,fun x => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  apply add_nonneg
  · rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro j _
    simpa only [add_assoc,add_comm (b j)] using ha (x+b j)
  · apply Finset.sum_nonneg
    intro i _
    simpa only [add_assoc] using hb (x+a i)

theorem ep_smul {f : Space} {c : ℝ} (hc : 0 ≤ c) (h : EventuallyPositive f) :
    EventuallyPositive (c • f) := by
  obtain ⟨ι,t,n,a,ha⟩ := h
  refine ⟨ι,t,n,a,fun x => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact mul_nonneg hc (ha x)

def cone : PointedCone ℝ bounded where
  carrier := {v | EventuallyPositive v.val}
  zero_mem' := ep_of_nonneg fun _ => le_rfl
  add_mem' := ep_add
  smul_mem' := fun c => ep_smul c.2

#print axioms ep_add
end Means
end N18.Majority
