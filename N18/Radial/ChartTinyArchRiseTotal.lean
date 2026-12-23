import N18.Radial.ChartTinyArchRiseGain

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Column TinyNative.Delta.Rank Finset TinyNative.Delta.Curve
variable {vq : ℚ} {D A : Set Table} {d : Table → ℝ} {bs : List Block} {w c : Values}


theorem total (hq : 0 < vq) (g : Cover d D (lengthen vq bs)) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ D) :
    (∑ i, vector w i * shareBy vq d A w i) ≤ 2*(∫ x in A, d x ∂tableLaw)/vq := by
  simp only [shareBy,← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Column.assigned_total g hw hd hi sub) (Rat.cast_nonneg.mpr hq.le)

theorem costs (h : 1 ≤ vq) {K : Bank.Rates}
    (ha : Obstruction K d A) (hc : ∀ i, 0 ≤ vector c i) :
    ∑ i : Axis, sizeFee true i.1 * Credit.residual (normalized vq A) (vector c) i ≤
      27/2000 := by
  refine le_trans (sum_le_sum ?_) (Column.costs ha hc)
  intro i _
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub ?_ le_rfl)) ?_
  · have ht : 0 ≤ Cap.twin (masses A) i := by
      rw [← Cap.mid_total]; exact integral_nonneg (Cap.mid_nn i)
    exact div_le_self ht (by exact_mod_cast h)
  have ht : ∀ k, 0 ≤ (catalogue k).m := by decide +kernel
  have h₀ : (0:ℝ) ≤ (catalogue i.1).m := Rat.cast_nonneg.mpr (ht _)
  unfold sizeFee
  split
  · rw [if_pos rfl]
    exact div_nonneg (le_min (div_nonneg h₀ (by norm_num)) (by norm_num)) (by norm_num)
  exact le_rfl

theorem symmetric (q : ℚ) (i : Axis) :
    Credit.residual (normalized q A) (vector c) (Cap.swap i) =
      Credit.residual (normalized q A) (vector c) i := by
  unfold Credit.residual normalized Cap.twin
  rw [Cap.swap_swap,symm,add_comm]

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
