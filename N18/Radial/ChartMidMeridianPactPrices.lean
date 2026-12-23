import N18.Radial.ChartMidMeridianPactPartner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open Pact
open Quick

variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {v : Axis → ℝ}
  {U : TinyNative.Cells} {g : Base} {r : TinyNative.Delta.Rates}
  {p m a : Axis → ℚ} {zs : List Patch}

theorem joined {i : Axis} {y : ℚ}
    (hb : ∀ i j, K i j ≤ (U i j:ℝ)) (hn : ∀ i j, 0 ≤ K i j)
    (hm : ∀ j, masses A j ≤ (m j:ℝ))
    (hq : Tiny.quote (shadow U) (masses A) i ≤ (y:ℝ)) :
    Tiny.quote K (masses A) i ≤
      ((TinyNative.sum (fun j => if j.1.val < 9 then U i j * m j else 0) + y:ℚ):ℝ) := by
  rw [Rat.cast_add,Pole.Native.sum_eq,Rat.cast_sum]
  refine le_trans ?_ (add_le_add le_rfl hq)
  rw [Tiny.quote,Tiny.quote,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [shadow]
  by_cases hj : j.1.val < 9
  · rw [if_pos hj,if_pos hj,zero_mul,add_zero,Rat.cast_mul]
    exact mul_le_mul (hb i j) (hm j) (masses_nn A j) ((hn i j).trans (hb i j))
  rw [if_neg hj,if_neg hj,Rat.cast_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (hb i j) (masses_nn A j)

theorem improved (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q)
    (hv : ∀ i, Tiny.partner i → v i = 0)
    (ha : Obstruction K (Q.residual v) A) (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ)) (hn : ∀ i j, 0 ≤ K i j)
    (hg : ∀ B ∈ zs, B.Good) (hs : Safe Q v (Tiny.quote K (masses A)) zs)
    (hp : ∀ i, Tiny.quote K (masses A) i ≤ (p i:ℝ))
    (hm : ∀ i, masses A i ≤ (m i:ℝ))
    (hw : ∀ i, Tiny.quote K (masses A) i ≤ (a i:ℝ)) :
    ∀ i, Tiny.quote K (masses A) i ≤ ((Pact.refinePrices U
      (Pact.ledger U (zs.map (piece g r))) p m a).get i:ℝ) := by
  intro i
  simp only [Pact.refinePrices]
  rw [Pole.Native.get_eq,Pact.direct]
  split
  next e =>
    rw [Rat.cast_min]
    exact le_min (hw i) (joined hb hn hm (partner_quote ha ho (invoice h k hv hp hg hs U i e)))
  exact hw i

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
end
end N18.Interpolation.LabelLaw.Ball
