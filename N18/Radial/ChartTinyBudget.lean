import N18.Radial.ChartTinyReduction
import N18.Radial.ChartRates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers

section Sums
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {I : Type} [Fintype I] {f : I → X → ℝ}

theorem bill_int (hi : ∀ i, Integrable (f i) μ) (v : I → ℝ) :
    Integrable (bill f v) μ :=
  integrable_finsetSum _ fun i _ => (hi i).mul_const _

theorem bill_integral (hi : ∀ i, Integrable (f i) μ) (v : I → ℝ) (A : Set X) :
    (∫ x in A, bill f v x ∂μ) = ∑ i, v i * totals μ f A i := by
  unfold bill
  rw [integral_finsetSum _ fun i _ => ((hi i).mul_const (v i)).integrableOn]
  exact sum_congr rfl fun i _ => by rw [integral_mul_const,mul_comm]; rfl
end Sums

/-- Two independent bounds on northern mass, one with a weight that
vanishes at the equator and one without it. -/
def sizeFee (b : Bool) (j : Fin 22) : ℝ :=
  if j.val < 9 then
    if b then min ((catalogue j).m / (19/200:ℝ)) 1 / (381/400) else 1
  else 0

def sizeLimit (b : Bool) : ℝ := if b then 27/2000 else 99/2000

def toKey (i : Fin 9) : Fin 22 := ⟨i.val,by omega⟩

theorem toKey_north : ∀ i,
    (catalogue (toKey i)).straight = true ∧
    (catalogue (toKey i)).positive = true := by decide +kernel

theorem first_nine (b : Bool) (F : Fin 22 → ℝ) :
    (∑ j, F j * sizeFee b j) = ∑ i, F (toKey i) * sizeFee b (toKey i) := by
  symm
  refine Fintype.sum_of_injective toKey
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin 22 => i.val) h)) _ _ ?_ (fun _ => rfl)
  intro j hj
  have h : ¬ j.val < 9 := fun g => hj ⟨⟨j.val,g⟩,rfl⟩
  simp [sizeFee,h]

set_option maxHeartbeats 1000000 in
theorem sum_weights (b : Bool) (z : ℝ) :
    (∑ i, (catalogue (toKey i)).node.weight z * sizeFee b (toKey i)) =
      if b then Hats.rise 0 (19/200) |z| / (381/400) else 1 := by
  cases b <;> norm_num [Fin.sum_univ_succ,toKey,catalogue,Key.node,Node.weight,
    sizeFee,Hats.hat,Hats.rise]
  ring

theorem bill_size (b : Bool) (x : Table) :
    bill mark (fun i => sizeFee b i.1) x =
      columnValue true true (fun R => if b then NorthSize.weight R else 1) x := by
  unfold bill
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul]
  rw [first_nine]
  unfold mark feature columnValue
  simp only [(toKey_north _).1,(toKey_north _).2]
  by_cases h : (x.1.2,x.2) = (true,true)
  · simp only [if_pos h,Node.component_sum]
    exact sum_weights b _
  · simp [h]

theorem size_integral {A : Set Table} (ha : MeasurableSet A) (b : Bool) :
    (∑ i, sizeFee b i.1 * masses A i) =
      if b then NorthSize.q (northTag ⁻¹' A) else uniform.real (northTag ⁻¹' A) := by
  have h : Integrable (fun R => if b then NorthSize.weight R else 1) uniform := by
    cases b
    · exact integrable_const 1
    · exact NorthSize.weight_int
  rw [show (∑ i, sizeFee b i.1 * masses A i) =
      (∫ x in A, bill mark (fun i => sizeFee b i.1) x ∂tableLaw) from
      (bill_integral mark_int _ _).symm]
  simp_rw [bill_size]
  rw [column_integral _ _ h ha]
  cases b
  · simp [northTag]
  · rfl

theorem Obstruction.size_cut {K : Rates} {d : Table → ℝ} {A : Set Table}
    (ha : Obstruction K d A) (b : Bool) :
    (∑ i, sizeFee b i.1 * masses A i) ≤ sizeLimit b := by
  rw [size_integral ha.meas]
  cases b
  · exact ha.mass
  · exact ha.size

/-- Dual bound for a row of the exposure. Taking the minimum over
several prices or several valid budgets can only strengthen the result. -/
theorem knapsack {I : Type} [Fintype I] {x w m : I → ℝ}
    {δ p : ℝ} (h : (∑ i, w i * x i) ≤ δ)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ m i) (hp : 0 ≤ p)
    (a : I → ℝ) :
    (∑ i, a i * x i) ≤ p * δ + ∑ i, max 0 (a i - p*w i) * m i := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h hp) le_rfl)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have v := mul_le_mul (le_max_right 0 (a i - p*w i)) (hm i)
    (hx i) (le_max_left _ _)
  linarith only [v]

theorem Obstruction.cap {K : Rates} {d : Table → ℝ} {A : Set Table}
    (ha : Obstruction K d A) {m : Axis → ℝ}
    (hm : ∀ i, masses A i ≤ m i) (a : Axis → ℝ) (b : Bool)
    {p : ℝ} (hp : 0 ≤ p) :
    (∑ i, a i * masses A i) ≤ p * sizeLimit b +
      ∑ i, max 0 (a i - p*sizeFee b i.1) * m i :=
  knapsack (ha.size_cut b) (masses_nn A) hm hp a

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
