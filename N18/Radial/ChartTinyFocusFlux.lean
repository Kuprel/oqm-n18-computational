import N18.Radial.ChartTinyFocusFlowBudget
import N18.Radial.ChartLatitudeFluxWindow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Shifted

theorem FreeBound.of_meter {T : Tilt} {K : Bank.Rates} {U : Axis → Axis → ℚ}
    {l r δ : ℚ} {n : ℕ} {μ : ℝ} {w : Axis → ℝ}
    (hk : ∀ i j, K i j ≤ (U i j:ℝ))
    (hd : 0 < (δ:ℝ)) (hs : (δ:ℝ) ≤ 1/10)
    (hl : (l:ℝ) ≤ (T.starRotation false).h)
    (hr : (T.starRotation true).h ≤ (r:ℝ))
    (hm : 0 < μ) (hw : ∀ a, μ ≤ (T.starRotation a).w)
    (hp : ∀ i, (reach T / μ) *
      ((Meter.flux Pole.Native.table (intervalSlice l r δ n) U).get i:ℝ) ≤ w i) :
    FreeBound T K w := by
  refine FreeBound.of_value (U := fun i => Details.values (Meter.series (U i))) (n := n)
      ?_ hd hs hl hr hm hw ?_
  · intro i j
    rw [Details.values,Meter.series,Pole.Native.get_eq]
    exact (hk i j).trans (Rat.cast_le.mpr (Arch.Fleet.le_up _))
  intro i
  exact (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr
    (Details.flux_bound Pole.Native.table (intervalSlice l r δ n) U i))
    (div_nonneg (reach_nn T) hm.le)).trans (hp i)

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
