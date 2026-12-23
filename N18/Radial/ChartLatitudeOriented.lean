import N18.Radial.ChartTinyFocusSet
import N18.Radial.ChartTinyArchVanePrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

/-- Distribute each pair's cost between its endpoints. The allocation D
can be asymmetric. This permits rows for secondary labels and zero
height to vanish even though their incoming rates can be positive. -/
theorem oriented_energy {D K : Bank.Rates} {m v : Axis → ℝ}
    (hn : ∀ i, 0 ≤ m i) (hd : ∀ i j, K i j ≤ D i j + D j i)
    (hv : ∀ i, Tiny.quote D m i ≤ v i) :
    quadratic K m ≤ 2 * ∑ i, v i * m i := by
  let F := fun i j => D i j * m j * m i
  have h : ∑ i, ∑ j, F i j ≤ ∑ i, v i * m i := by
    refine sum_le_sum fun i _ => ?_
    unfold F
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hv i) (hn i)
  calc
    _ ≤ ∑ i, ∑ j, (F i j + F j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hd i j) (hn i)) (hn j))
      unfold F
      exact le_of_eq (by ring)
    _ = 2 * ∑ i, ∑ j, F i j := by
      simp only [sum_add_distrib]
      rw [two_mul]
      exact congrArg ((∑ i, ∑ j, F i j) + ·) sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

theorem oriented_close {A : Set Table} {d : Table → ℝ} {D K : Bank.Rates}
    {v : Axis → ℝ} (ha : Obstruction K d A)
    (hi : Integrable d tableLaw)
    (hd : ∀ i j, K i j ≤ D i j + D j i)
    (hv : ∀ i, Tiny.quote D (masses A) i ≤ v i)
    (hp : ∀ x ∈ A, Interior x.1.1 → bill mark v x ≤ d x) : False := by
  have h : (∫ x in A, bill mark v x ∂tableLaw) ≤ ∫ x in A, d x ∂tableLaw := by
    refine integral_mono_ae (bill_int mark_int v).integrableOn hi.integrableOn ?_
    filter_upwards [ae_restrict_mem ha.meas,ae_restrict_of_ae Mesh.almost] with x hx hx'
    exact hp x hx hx'
  rw [bill_integral mark_int] at h
  exact ha.bad.not_ge ((oriented_energy (masses_nn A) hd hv).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)))

/-- A single upper bound on the remaining masses can be shared by all
choices of orientation and all price comparisons. -/
theorem oriented_cap {Q : Scenario} {A : Set Table} {D K : Bank.Rates}
    {v m w : Axis → ℝ} (ha : Obstruction K (Q.residual w) A)
    (hn : ∀ i j, 0 ≤ D i j) (hd : ∀ i j, K i j ≤ D i j + D j i)
    (hm : ∀ i, masses A i ≤ m i) (hv : ∀ i, Tiny.quote D m i ≤ v i)
    (hp : ∀ x ∈ A, Interior x.1.1 → bill mark v x ≤ Q.residual w x) : False :=
  oriented_close ha (Q.residual_int _) hd (fun i => (quote_mono hn hm i).trans (hv i)) hp

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
