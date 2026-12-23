import N18.Radial.UpperPrices

namespace N18.Interpolation.Ranked
noncomputable section

open Finset
variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]

/-- A matrix bound in the common feature basis. The weight of each vertex is
already included in H. The entries of charge at the equator can be zero,
so there is a separate allowance for the zero feature. -/
structure Factors (I : Type) [Fintype I] (P : K × K → ℝ) (w : K → ℝ) where
  H : K → I → ℝ
  A : I → I → ℝ
  B : I → I → ℝ
  rate : I → ℝ
  base : I → ℝ
  charge : I → ℝ
  zero : I → ℝ
  extra : K → ℝ
  hH : ∀ j l, 0 ≤ H j l
  hA : ∀ k l, 0 ≤ A k l
  hB : ∀ k l, 0 ≤ B k l
  hr : ∀ l, 0 ≤ rate l
  hb : ∀ l, 0 ≤ base l
  hz : ∀ l, 0 ≤ zero l
  he : ∀ j, 0 ≤ extra j
  mass : ∀ j, ∑ l, charge l * H j l ≤ w j + extra j
  cap : ∀ k l, A k l ≤ rate k * charge l + base k * zero l
  pair : ∀ i j, P (i,j) + P (j,i) ≤
    ∑ k, H i k * (∑ l, (A k l + B k l) * H j l)

namespace Factors
variable {P : K × K → ℝ} {w : K → ℝ} (F : Factors I P w)

def kernel : Kernel I P w where
  left := F.H
  capped k j := ∑ l, F.A k l * F.H j l
  free k j := ∑ l, F.B k l * F.H j l
  ratio := F.rate
  offset k j := F.rate k * F.extra j + F.base k * ∑ l, F.zero l * F.H j l
  pos := F.hH
  cap_pos k j := sum_nonneg fun l _ => mul_nonneg (F.hA k l) (F.hH j l)
  free_pos k j := sum_nonneg fun l _ => mul_nonneg (F.hB k l) (F.hH j l)
  ratio_pos := F.hr
  offset_pos k j := add_nonneg (mul_nonneg (F.hr k) (F.he j))
    (mul_nonneg (F.hb k) (sum_nonneg fun l _ => mul_nonneg (F.hz l) (F.hH j l)))
  major k j := by
    calc
      _ ≤ ∑ l, (F.rate k * F.charge l + F.base k * F.zero l) * F.H j l :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (F.cap k l) (F.hH j l)
      _ = F.rate k * (∑ l, F.charge l * F.H j l) +
          F.base k * (∑ l, F.zero l * F.H j l) := by
        simp only [add_mul, mul_assoc, sum_add_distrib, mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (F.mass j) (F.hr k)
        rw [mul_add] at h
        rw [← add_assoc]
        exact add_le_add h le_rfl
  pair i j := by
    simpa only [add_mul, sum_add_distrib] using F.pair i j

/-- One vector of cumulative feature masses suffices for a price query. -/
def moments (f : K → ℝ) (l : I) := ∑ j, F.H j l * f j

def limit (δ : ℝ) (k : I) :=
  F.rate k * (δ + ∑ j, F.extra j) +
    F.base k * ∑ j, ∑ l, F.zero l * F.H j l

def query (u z : I → ℝ) (k : I) :=
  min (∑ l, F.A k l * u l) (z k) + ∑ l, F.B k l * u l

theorem exact_query (δ : ℝ) (f : K → ℝ) (k : I) :
    F.kernel.bound δ f k = F.query (F.moments f) (F.limit δ) k := by
  have mv (a : I → ℝ) : (∑ j, (∑ l, a l * F.H j l) * f j) =
      ∑ l, a l * F.moments f l := by
    simp only [moments, sum_mul, mul_assoc, mul_sum]
    exact sum_comm
  simp only [Kernel.bound, kernel, query, limit, mv, sum_add_distrib, ← mul_sum]
  rw [mul_add, add_assoc]

theorem query_bound {δ : ℝ} {f : K → ℝ} {u z : I → ℝ}
    (mass : ∀ l, F.moments f l ≤ u l) (cap : ∀ l, F.limit δ l ≤ z l) (k : I) :
    F.kernel.bound δ f k ≤ F.query u z k := by
  rw [F.exact_query]
  exact add_le_add (min_le_min
    (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (mass l) (F.hA k l)) (cap k))
    (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (mass l) (F.hB k l))

theorem feasible {δ : ℝ} {v : R → I → ℝ} {a : K → R → ℝ}
    {U : Bool → R → I → ℝ} {z : I → ℝ}
    (mass : ∀ b k l, F.moments (fun j => cdf a b j k) l ≤ U b k l)
    (cap : ∀ l, F.limit δ l ≤ z l)
    (check : ∀ k l, (F.query (U true k) z l + F.query (U false k) z l)/2 ≤ v k l) :
    F.kernel.Feasible δ a v := by
  intro k l
  exact le_trans (div_le_div_of_nonneg_right (add_le_add (F.query_bound (mass true k) cap l)
    (F.query_bound (mass false k) cap l)) (by norm_num)) (check k l)

#print axioms feasible
end Factors
end
end N18.Interpolation.Ranked
