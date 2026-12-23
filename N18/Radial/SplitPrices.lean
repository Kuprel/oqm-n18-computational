import N18.Radial.PoleEnd

namespace N18.Interpolation.Ranked
noncomputable section

open Finset
variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]

/-- Split the weight of a vertex between two ranks. -/
structure Split (R : Type) where
  lo : R
  hi : R
  r : ℝ
  pos : 0 ≤ r
  cap : r ≤ 1

namespace Split

variable (s : Split R)

def weights (j : R) : ℝ := (if s.lo = j then s.r else 0) +
  (if s.hi = j then 1 - s.r else 0)

omit [Fintype R] in
theorem nonneg (j : R) : 0 ≤ s.weights j := by
  unfold weights
  exact add_nonneg (ite_nonneg s.pos le_rfl) (ite_nonneg (sub_nonneg.mpr s.cap) le_rfl)

theorem total : ∑ j, s.weights j = 1 := by
  simp [weights,sum_add_distrib]

theorem pay (p : R → ℝ) :
    ∑ j, s.weights j * p j = s.r * p s.lo + (1 - s.r) * p s.hi := by
  simp [weights,add_mul,sum_add_distrib,ite_mul]

end Split

namespace Kernel
variable {P : K × K → ℝ} {w : K → ℝ} (F : Kernel I P w) {δ : ℝ}

def price (v : R → I → ℝ) (i : K) (k : R) := ∑ l, F.left i l * v k l

/-- Upper prices may be proposed by any solver. Their validity only uses
the cumulative weights of the proposed split. -/
def Feasible (δ : ℝ) (a : K → R → ℝ) (v : R → I → ℝ) :=
  ∀ k l, (F.bound δ (fun j => cdf a true j k) l +
    F.bound δ (fun j => cdf a false j k) l) / 2 ≤ v k l

theorem price_bound {v : R → I → ℝ} {a : K → R → ℝ} (h : F.Feasible δ a v) (i : K) (k : R) :
    (F.value δ (fun j => cdf a true j k) i +
      F.value δ (fun j => cdf a false j k) i) / 2 ≤ F.price v i k := by
  unfold value price
  rw [← sum_add_distrib,sum_div]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h k l) (F.pos i l)

theorem split_pay {v : R → I → ℝ} {a : K → Split R}
    (h : F.Feasible δ (fun j => (a j).weights) v) (i : K) :
    F.pay δ (fun j => (a j).weights) i ≤
      (a i).r * F.price v i (a i).lo + (1 - (a i).r) * F.price v i (a i).hi := by
  rw [← (a i).pay (F.price v i)]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (F.price_bound h i k) ((a i).nonneg k)

theorem split_cut {v : R → I → ℝ} {a : K → Split R} {m s : K → ℝ}
    (h : F.Feasible δ (fun j => (a j).weights) v)
    (bill : ∀ i, (a i).r * F.price v i (a i).lo +
      (1 - (a i).r) * F.price v i (a i).hi ≤ m i)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1) (size : ∑ i, s i * w i ≤ δ) :
    ∑ p : K × K, s p.1 * s p.2 * P p ≤ ∑ i, s i * m i :=
  F.fractional (a := fun i => (a i).weights) (fun i => (a i).nonneg)
    (fun i => (a i).total) (fun i => (F.split_pay h i).trans (bill i)) hs hu size

/-- On a band of cut sizes we may pay an additive error at each vertex.
The sum of errors must fit within the discount at the smallest size. -/
theorem split_band {v : R → I → ℝ} {a : K → Split R} {m s e : K → ℝ} {r t : ℝ}
    (h : F.Feasible δ (fun j => (a j).weights) v)
    (bill : ∀ i, (a i).r * F.price v i (a i).lo +
      (1 - (a i).r) * F.price v i (a i).hi ≤ m i + e i - r * w i)
    (he : ∀ i, 0 ≤ e i) (hr : 0 ≤ r) (he' : ∑ i, e i ≤ r * t)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1)
    (size : ∑ i, s i * w i ∈ Set.Icc t δ) :
    ∑ p : K × K, s p.1 * s p.2 * P p ≤ ∑ i, s i * m i := by
  refine (F.split_cut (m := fun i => m i + e i - r * w i) h bill hs hu size.2).trans ?_
  have ep : (∑ i, s i * e i) ≤ r * ∑ i, s i * w i :=
    (sum_le_sum fun i _ => mul_le_of_le_one_left (he i) (hu i)).trans
      (he'.trans (mul_le_mul_of_nonneg_left size.1 hr))
  have eq (i : K) : s i * (r * w i) = r * (s i * w i) := by ring
  simp only [mul_sub, mul_add, eq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [ep]

#print axioms split_cut
#print axioms split_band
end Kernel
end
end N18.Interpolation.Ranked
