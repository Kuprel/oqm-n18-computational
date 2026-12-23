import N18.Majority.Allowance

/-! # Dominating the actual transferred mass by the averaged trace -/
noncomputable section
namespace N18.Majority
open Wheel

def Weights.InUnit (f : Weights) :=
  f.Nonneg ∧ f.s₁ ≤ 1 ∧ f.s₂ ≤ 1 ∧ f.s₃ ≤ 1 ∧ f.center ≤ 1 ∧ f.b₁ ≤ 1 ∧ f.b₂ ≤ 1 ∧ f.b₃ ≤ 1

theorem Weights.dot_nonneg {f g : Weights} (hf : f.Nonneg) (hg : g.Nonneg) : 0 ≤ f.dot g := by
  obtain ⟨a,b,c,d,e,h,i⟩ := hf
  obtain ⟨j,k,l,m,n,p,q⟩ := hg
  unfold dot
  positivity

theorem Weights.dot_le {f g : Weights} (hf : f.Nonneg) (hg : g.InUnit) :
    f.dot g ≤ f.mass := by
  obtain ⟨a,b,c,d,e,h,i⟩ := hf
  obtain ⟨_,j,k,l,m,n,p,q⟩ := hg
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_of_le_one_right a j) (mul_le_of_le_one_right b k))
    (mul_le_of_le_one_right c l)) (mul_le_of_le_one_right d m)) (mul_le_of_le_one_right e n))
    (mul_le_of_le_one_right h p)) (mul_le_of_le_one_right i q)

theorem Selection.Ok.range {f : Selection} (h : f.Ok) (x χ θ : ℝ) :
    (f.tests x χ θ).InUnit := by
  have g (k : Family) := (h.south k).range x
  exact ⟨⟨(g _ _).1,(g _ _).1,(g _ _).1,(g _ _).1,(g _ _).1,(g _ _).1,(g _ _).1⟩,
    (g _ _).2,(g _ _).2,(g _ _).2,(g _ _).2,(g _ _).2,(g _ _).2,(g _ _).2⟩

theorem debit_upper (R : Mean Trace) {a b c : Source} (ha : a.total ≤ R Trace.one)
    (hb : b.total ≤ R Trace.two) (hc : c.total ≤ R Trace.three) {f : Weights} (hf : f.Nonneg) :
    (move a.total b.total c.total (R fun t => units t.i) (R fun t => units t.j)
      (R fun t => units t.k)).dot f ≤ R (fun t => t.distribution.dot f) := by
  unfold Trace.one at ha
  unfold Trace.two at hb
  unfold Trace.three at hc
  simp only [units_sum,R.add] at ha hb hc
  have e := mul_le_mul_of_nonneg_right ha hf.1
  have g := mul_le_mul_of_nonneg_right hb hf.2.1
  have h := mul_le_mul_of_nonneg_right hc hf.2.2.1
  simp only [Weights.dot,Trace.distribution,move,Trace.total,units_sum,R.add,R.right]
  linarith only [e,g,h]

namespace Slice
variable {m n : ℕ} {a : Design m n} {c s t u x : ℝ}
  {o : Corridor a c s} (b : Slice a x) (w : Observation o t u) (q : CircleIx n × Offset n)

def outcomes (α : Bool) :=
  fromOutcomes (firstSource c s t u x b.angle (actual q))
    (secondSource c s t u x b.angle (actual q)) (thirdSource c s t u x (actual q))
    (b.i w q) (b.j w q) (b.k w q) α

def amount (f : Selection) (α : Bool) :=
  (b.outcomes w q α).dot (f.tests x b.angle (actual q))

def marginal (f : Selection) := b.amount w q f true + b.amount w q f false

variable [NeZero n] {f : Selection}
theorem nonnegative (hf : f.Ok) (α : Bool) : 0 ≤ b.amount w q f α :=
  Weights.dot_nonneg ((b.feasible w q).nonneg α) (hf.range _ _ _).1

theorem debit (hf : f.Ok) :
    b.marginal w q f ≤ b.pool w q (fun r => r.distribution.dot (f.tests x b.angle (actual q))) := by
  unfold marginal amount outcomes
  rw [both_outcomes]
  exact debit_upper _ (b.first_due w q) (b.second_due w q) (b.third_due w q) (hf.range _ _ _).1

#print axioms debit
end Slice
end N18.Majority
