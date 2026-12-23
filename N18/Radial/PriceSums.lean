import N18.Radial.PriceMoments

namespace N18.Interpolation.Ranked.Factors
noncomputable section

open Finset
variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]
  {P : K × K → ℝ} {w : K → ℝ} (F : Factors I P w)

/-- Sum a column of masses through rank k, with or without the boundary. -/
def running (D : R → I → ℝ) (b : Bool) (k : R) (l : I) :=
  ∑ r, D r l * wins b k r

theorem run_bound {D : R → I → ℝ} {a : K → R → ℝ}
    (h : ∀ r l, (∑ j, F.H j l * a j r) ≤ D r l) (b : Bool) (k : R) (l : I) :
    F.moments (fun j => cdf a b j k) l ≤ running D b k l := by
  unfold moments cdf running
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right (h r l) ?_
  unfold wins
  split <;> norm_num

def cost (v : R → I → ℝ) (a : K → Split R) (j : K) :=
  (a j).r * F.kernel.price v j (a j).lo +
    (1 - (a j).r) * F.kernel.price v j (a j).hi

/-- A rounded mass table gives a single upper price at each feature
and rank. Neither the search for a split nor its optimality is needed. -/
def prices (D : R → I → ℝ) (z : I → ℝ) (k : R) (l : I) :=
  (F.query (running D true k) z l + F.query (running D false k) z l) / 2

theorem priced {D : R → I → ℝ} {z : I → ℝ} {δ : ℝ} {a : K → Split R}
    (h : ∀ r l, (∑ j, F.H j l * (a j).weights r) ≤ D r l)
    (cap : ∀ l, F.limit δ l ≤ z l) :
    F.kernel.Feasible δ (fun j => (a j).weights) (F.prices D z) := by
  exact F.feasible (F.run_bound h) cap (fun _ _ => le_rfl)

/-- The total charge is the larger of the upper demand and the
price plus the discount, summed over vertices. -/
theorem cover {D : R → I → ℝ} {z : I → ℝ} {a : K → Split R}
    {s m : K → ℝ} {t δ γ : ℝ}
    (h : ∀ r l, (∑ j, F.H j l * (a j).weights r) ≤ D r l)
    (cap : ∀ l, F.limit δ l ≤ z l)
    (budget : (∑ i, max (m i) (F.cost (F.prices D z) a i + γ*w i)) ≤ 1 + γ*t)
    (hg : 0 ≤ γ) (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1)
    (size : ∑ i, s i * w i ∈ Set.Icc t δ) :
    (∑ p : K × K, s p.1 * s p.2 * P p) + (∑ i, (1 - s i) * m i) ≤ 1 := by
  let g (i : K) := max (m i) (F.cost (F.prices D z) a i + γ*w i)
  let e (i : K) := g i - m i
  have eq (i : K) : m i + e i = g i := by unfold e; ring
  apply F.kernel.upper_node (r := γ) (e := e) (F.priced h cap) _ _ hg _ hs hu size
  · intro i
    rw [eq, le_sub_iff_add_le]
    exact le_max_right _ _
  · intro i
    exact sub_nonneg.mpr (le_max_left _ _)
  · rw [← sum_add_distrib]
    simpa only [eq] using (show (∑ i, g i) ≤ 1 + γ*t from budget)

/-- The dual estimate uses the incidence gap at every vertex. -/
theorem cover_dual {D : R → I → ℝ} {z : I → ℝ} {a : K → Split R}
    {v : R → I → ℝ} {s d : K → ℝ} {δ : ℝ}
    (h : ∀ r l, (∑ j, F.H j l * (a j).weights r) ≤ D r l)
    (cap : ∀ l, F.limit δ l ≤ z l)
    (q : ∀ k l, F.prices D z k l ≤ v k l)
    (pay : ∀ i, F.cost v a i ≤ d i)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1)
    (size : ∑ i, s i * w i ≤ δ) :
    ∑ p : K × K, s p.1 * s p.2 * P p ≤ ∑ i, s i * d i :=
  F.kernel.split_cut (a := a) (v := v)
    (F.feasible (F.run_bound h) cap q) pay hs hu size

#print axioms cover
#print axioms cover_dual
end
end N18.Interpolation.Ranked.Factors
