import N18.Radial.ChartLatitudeMeridianFrontValid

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

namespace Grid.Main
open Pole

theorem all_paid {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {ss : List Fence} {zs : List Balance.Cell} {u : ℚ} {v : Axis → ℝ} {p w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q) (hs : reaches u 0 ss = true)
    (ok : Valid Q g r w ss u v zs)
    (hc : Balance.clear (coupon g p w) zs = true) {x : Table} (hx : x ∈ area Q w u v) :
    bill mark (fun i => (p i:ℝ)) x ≤ Q.residual (fun i => (w i:ℝ)) x := by
  obtain ⟨ps,rfl,sub,cover⟩ := ok
  obtain ⟨z,hz,ha,hb⟩ := cover x hx
  obtain ⟨hg,hn,hl⟩ := plots hs (sub hz)
  rw [Balance.clear,List.all_map] at hc
  have hm := of_decide_eq_true (List.all_eq_true.mp hc z hz)
  by_contra! hf
  exact hb.not_ge ((narrow h k hg hn hl ha hf.le).trans (Rat.cast_le.mpr hm))

theorem pay_stop {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {ss : List Fence} {zs : List Balance.Cell}
    {u : ℚ} {w m : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hs : reaches u 0 ss = true)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ u)
    (hn : ∀ i j, 0 ≤ K i j) (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hk : ∀ i j, K i j = K j i)
    (ho : ∀ i j, live i = false → live j = false → K i j = 0)
    (hm : ∀ i, masses A i ≤ (m i:ℝ))
    (ok : Valid Q g r w ss u (Tiny.quote K (masses A)) zs)
    (hc : Balance.clear (coupon g (finalPrices U m) w) zs = true) : False := by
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
      exact all_paid h k hs ok hc (x:=x)
        ⟨⟨hp,hi,lt_of_le_of_ne (Q.T.xi_range _).1 hy.symm,hu x hx hi hp⟩,ha.active x hx⟩
    · rw [bill_partner hl hp,residual_nonprimary hd hp]
      exact Q.nonneg x
  rw [bill_integral mark_int] at hit
  exact ha.bad.not_ge ((oriented_energy (masses_nn A) (split_pair hn hk ho)
    (allocated_le hn hb hm)).trans (mul_le_mul_of_nonneg_left hit (by norm_num)))

end Grid.Main

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
