import N18.Radial.ChartLatitudeMeridianCleared
import N18.Radial.ChartLatitudeMeridianAllocated

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch

theorem stop {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {ss : List Fence}
    {u s : ℚ} {w m : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hs : reaches u 0 ss = true)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ u)
    (hn : ∀ i j, 0 ≤ K i j) (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hk : ∀ i j, K i j = K j i)
    (ho : ∀ i j, live i = false → live j = false → K i j = 0)
    (hm : ∀ i, masses A i ≤ (m i:ℝ))
    (hc : cleared g r ss (finalPrices U m) w s = true) : False := by
  let v := fun i => (finalPrices U m i:ℝ)
  let a := fun i => (w i:ℝ)
  have hd : ∀ i, Tiny.partner i → a i = 0 := by
    intro i hi
    simp only [a,hw i hi,Rat.cast_zero]
  have hl : ∀ i, Tiny.partner i → v i = 0 := by
    intro i hi
    simp [v,finalPrices,partner_dead hi]
  have hit : (∫ x in A, bill mark v x ∂tableLaw) ≤ ∫ x in A, Q.residual a x ∂tableLaw := by
    refine integral_mono_ae (bill_int mark_int v).integrableOn (Q.residual_int a).integrableOn ?_
    filter_upwards [ae_restrict_mem ha.meas, ae_restrict_of_ae Mesh.almost,
      ae_restrict_of_ae (Arch.roots_null Q.T root)] with x hx hi hy
    by_cases hp : primary x
    · rw [root_height] at hy
      exact cleared_ok h k hs hc (x:=x)
        ⟨hp,hi,lt_of_le_of_ne (Q.T.xi_range _).1 hy.symm,hu x hx hi hp⟩
    · rw [bill_partner hl hp,residual_nonprimary hd hp]
      exact Q.nonneg x
  rw [bill_integral mark_int] at hit
  exact ha.bad.not_ge ((oriented_energy (masses_nn A) (split_pair hn hk ho)
    (allocated_le hn hb hm)).trans (mul_le_mul_of_nonneg_left hit (by norm_num)))

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
