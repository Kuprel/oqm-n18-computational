import N18.Radial.ChartTinyFocusCollect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Shifted

theorem measured {g : Base} {r : TinyNative.Delta.Rates} {Q : Scenario}
    {v : Axis → ℝ} {W : Walk} {U : Leg → ℚ}
    (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hw : reached W U = true)
    (hu : Inside Q.T U) (hv : ∀ i, Tiny.partner i → v i = 0) (p : Axis → ℚ) :
    Charges (sublevel (remaining Q.T) (Q.residual v) (fun i => (p i:ℝ)))
      (fun i => ((Meter.tally (Meter.arrange (sheets g r W)) (Meter.series p)).get i:ℝ)) := by
  have he (j : Axis) : (p j:ℝ) ≤ (Details.values (Meter.series p) j:ℝ) := by
    rw [Details.values,Meter.series,Pole.Native.get_eq]
    exact Rat.cast_le.mpr (Arch.Fleet.le_up _)
  intro i
  refine (Major.widen (total_mean h k hw hu hv (Details.values (Meter.series p)) i)
    (Rat.cast_le.mpr (Details.tally_ge g r (Meter.series p) i hw))).restrict ?_
  exact fun x hx => ⟨hx.1,hx.2.trans (bill_mono he x)⟩

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
