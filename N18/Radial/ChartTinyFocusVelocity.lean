import N18.Radial.ChartTinyFocusFlux

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Shifted

theorem Speed.of_meter {s : Stream.Slice} {K : Bank.Rates} {U : Axis → Axis → ℚ}
    {l r μ : ℝ} (hm : 0 < μ) (hs : (s.δ:ℝ) ≤ 1/10)
    (hc : Contains s l r μ) (hk : ∀ i j, K i j ≤ (U i j:ℝ)) :
    Speed K l r μ s.δ (fun i => (Meter.flux Pole.Native.table s U).get i) := by
  have hu (i j : Axis) : K i j ≤ (Details.values (Meter.series (U i)) j:ℝ) := by
    rw [Details.values,Meter.series,Pole.Native.get_eq]
    exact (hk i j).trans (Rat.cast_le.mpr (Arch.Fleet.le_up _))
  intro D E hl hr h hd he dd ee hx hg
  have a := speed_of_value hm hs hc hu D E hl hr h hd he dd ee hx hg
  exact a.widen fun i => mul_le_mul_of_nonneg_left
    (Rat.cast_le.mpr (Details.flux_bound Pole.Native.table s U i))
    (div_nonneg (sub_nonneg.mpr h) hm.le)

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
