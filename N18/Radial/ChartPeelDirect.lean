import N18.Radial.ChartTinySparse
import N18.Radial.ChartTinyRemoval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


/-- Every nonzero edge has at least one live end. Charge it there,
splitting it equally when both ends are live. -/
def direct (K : Rates) : Rates := fun i j =>
  if live i then (if live j then K i j/2 else K i j) else 0

variable {K : Rates} {d : Table → ℝ} {A : Set Table}

theorem direct_nn (h : ∀ i j, 0 ≤ K i j) (i j : Axis) :
    0 ≤ direct K i j := by
  unfold direct
  split
  · split
    · exact div_nonneg (h _ _) (by norm_num)
    · exact h _ _
  exact le_rfl

theorem direct_add (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    (i j : Axis) : direct K i j + direct K j i = K i j := by
  unfold direct
  rw [hs j i]
  cases h : live i <;> cases g : live j <;> simp
  · exact (hz i j h g).symm
theorem double (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0) (m : Axis → ℝ) :
    quadratic K m = 2 * ∑ i, quote (direct K) m i * m i := by
  simp only [quadratic,quote,sum_mul,two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination -(m i * m j) * direct_add hs hz i j

theorem reject (h : Obstruction K d A) (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    (hi : Integrable d tableLaw) (u : Axis → ℝ)
    (hu : ∀ i, quote (direct K) (masses A) i ≤ u i)
    (paid : ∀ x ∈ A, Interior x.1.1 → bill mark u x ≤ d x) : False := by
  have b : (∫ x in A, bill mark (quote (direct K) (masses A)) x ∂tableLaw) ≤
      ∫ x in A, d x ∂tableLaw := by
    apply integral_mono_ae (bill_int mark_int _).integrableOn hi.integrableOn
    filter_upwards [ae_restrict_mem h.meas,ae_restrict_of_ae Mesh.almost] with x hx hr
    exact (bill_mono hu x).trans (paid x hx hr)
  rw [bill_integral mark_int] at b
  have a := h.bad
  rw [double hs hz] at a
  exact a.not_ge (mul_le_mul_of_nonneg_left b (by norm_num))

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball
