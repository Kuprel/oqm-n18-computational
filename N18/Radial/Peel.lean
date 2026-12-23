import N18.Radial.PriceSums

namespace N18.Interpolation.Ranked
noncomputable section

open Finset
variable {K : Type} [Fintype K]

/-- The pair mass inside a fractional selection. -/
def energy (P : K × K → ℝ) (s : K → ℝ) := ∑ p : K × K, s p.1 * s p.2 * P p

/-- Both orientations of a pair contribute to the cost of deleting a vertex. -/
def exposure (P : K × K → ℝ) (s : K → ℝ) (i : K) :=
  ∑ j, s j * (P (i,j) + P (j,i))

theorem add_selection (P : K × K → ℝ) (t u : K → ℝ) :
    energy P (fun i => t i + u i) =
      energy P t + energy P u + ∑ i, u i * exposure P t i := by
  have flip : (∑ i, ∑ j, u i * (t j * P (j,i))) =
      ∑ i, ∑ j, u j * (t i * P (i,j)) := sum_comm
  simp only [energy, Fintype.sum_prod_type, exposure, mul_add, mul_sum, sum_add_distrib]
  rw [flip]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem exposure_mono {P : K × K → ℝ} {v w : K → ℝ} (hp : ∀ i j, 0 ≤ P (i,j))
    (h : ∀ i, v i ≤ w i) (i : K) : exposure P v i ≤ exposure P w i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (add_nonneg (hp i j) (hp j i))

/-- Retaining t is enough if all removed mass can afford the full exposure
before removal. The bound on the residual deficit is unchanged. -/
theorem peel {P : K × K → ℝ} {s t m : K → ℝ} {ε : ℝ}
    (hp : ∀ i j, 0 ≤ P (i,j)) (h : ∀ i, t i ≤ s i)
    (paid : ∀ i, t i < s i → exposure P s i ≤ m i)
    (rest : energy P t ≤ (∑ i, t i * m i) + ε) :
    energy P s ≤ (∑ i, s i * m i) + ε := by
  let u := fun i => s i - t i
  have hu (i : K) : 0 ≤ u i := sub_nonneg.mpr (h i)
  have eq : (fun i => t i + u i) = s := funext fun i => add_sub_cancel _ _
  have pe : energy P u ≤ ∑ i, u i * exposure P u i := by
    simp only [energy, Fintype.sum_prod_type, exposure, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp j i))
      (mul_nonneg (hu i) (hu j))
  have sub : (∑ i, u i * exposure P u i) + (∑ i, u i * exposure P t i) ≤
      ∑ i, u i * m i := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    rcases (h i).eq_or_lt with he|hl
    · have hz : u i = 0 := sub_eq_zero.mpr he.symm
      simp [hz]
    · apply mul_le_mul_of_nonneg_left _ (hu i)
      refine le_trans ?_ (paid i hl)
      conv_rhs => rw [← eq]
      simp only [exposure,add_mul,sum_add_distrib]
      exact le_of_eq (add_comm _ _)
  have pay : (∑ i, t i * m i) + (∑ i, u i * m i) = ∑ i, s i * m i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul]
    exact congrArg (· * m i) (congrFun eq i)
  have a := add_selection P t u
  rw [eq] at a
  linarith only [rest,pe,sub,pay,a]

/-- Labels with zero mutual pair mass can all be allowed at once.
Charge their full exposure to the remaining labels. -/
theorem precharge {P : K × K → ℝ} {t u b m : K → ℝ} {ε : ℝ}
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, 0 ≤ u i * m i)
    (free : energy P u = 0) (charge : ∀ i, exposure P u i ≤ b i)
    (rest : energy P t ≤ (∑ i, t i * (m i - b i)) + ε) :
    energy P (fun i => u i + t i) ≤ (∑ i, (u i + t i) * m i) + ε := by
  have pay : (∑ i, t i * exposure P u i) ≤ ∑ i, t i * b i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (charge i) (ht i)
  have extra : 0 ≤ ∑ i, u i * m i := sum_nonneg fun i _ => hu i
  rw [add_selection, free]
  simp only [mul_sub, sum_sub_distrib] at rest
  simp only [add_mul, sum_add_distrib]
  linarith only [rest,pay,extra]

#print axioms peel
#print axioms precharge
end
end N18.Interpolation.Ranked
