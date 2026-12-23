import N18.Radial.SplitPrices

namespace N18.Interpolation.Ranked.Kernel
noncomputable section

open Finset
variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]
  {P : K × K → ℝ} {w : K → ℝ} (F : Kernel I P w)
  {δ : ℝ}

/-- A node certificate using upper bounds on the demand. The first sum
charges the part of the grid inside the cut. The second sum reserves the
remaining capacity for the complement. -/
theorem upper_node {v : R → I → ℝ} {a : K → Split R}
    {m s e : K → ℝ} {r t : ℝ}
    (h : F.Feasible δ (fun j => (a j).weights) v)
    (bill : ∀ i, (a i).r * F.price v i (a i).lo +
      (1 - (a i).r) * F.price v i (a i).hi ≤ m i + e i - r * w i)
    (he : ∀ i, 0 ≤ e i) (hr : 0 ≤ r)
    (budget : (∑ i, m i) + (∑ i, e i) ≤ 1 + r * t)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1)
    (size : ∑ i, s i * w i ∈ Set.Icc t δ) :
    (∑ p : K × K, s p.1 * s p.2 * P p) + (∑ i, (1 - s i) * m i) ≤ 1 := by
  have h₁ := F.split_cut (m := fun i => m i + e i - r * w i) h bill hs hu size.2
  have h₂ : (∑ i, s i * e i) ≤ ∑ i, e i :=
    sum_le_sum fun i _ => mul_le_of_le_one_left (he i) (hu i)
  have h₃ := mul_le_mul_of_nonneg_left size.1 hr
  have eq (i : K) : s i * (r * w i) = r * (s i * w i) := by ring
  simp only [mul_sub,mul_add,eq,sum_add_distrib,sum_sub_distrib,← mul_sum] at h₁
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [budget,h₁,h₂,h₃]

/-- All grid nodes may use different upper charges and rank assignments.
The common target distribution has total mass one. -/
theorem upper_cut {T J : Type} [Fintype T] [Fintype J]
    {U : T × T → ℝ} {d : T → ℝ} {B : Set T}
    {a b q : J → ℝ}
    (hd : ∑ i, d i = 1)
    (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i = 1)
    (pair : trapped U B ≤ ∑ i, q i * a i)
    (comp : ∑ i, Bᶜ.indicator d i ≤ ∑ i, q i * b i)
    (nodes : ∀ i, a i + b i ≤ 1) :
    trapped U B ≤ ∑ i, B.indicator d i := by
  classical
  have mass : (∑ i, B.indicator d i) + (∑ i, Bᶜ.indicator d i) = 1 := by
    rw [← hd,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i ∈ B <;> simp [e]
  have best : (∑ i, q i * a i) + (∑ i, q i * b i) ≤ 1 := by
    rw [← ht, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_of_le_one_right (hq i) (nodes i)
  linarith only [mass,best,pair,comp]

#print axioms upper_node
#print axioms upper_cut
end
end N18.Interpolation.Ranked.Kernel
