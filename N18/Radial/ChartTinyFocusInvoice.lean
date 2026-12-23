import N18.Radial.ChartTinyFocusBudget
import N18.Radial.ChartTinyFocusSheets

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Quick TinyNative.Delta.Shifted
open TinyNative.Delta.Shifted.Meter Arch.Fleet
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

namespace Details

theorem down_rat (x : ℤ) : rat (Quick.down (rat x)) = rat x := by
  rw [Quick.down,show rat x * (radix:ℚ) = x from div_mul_cancel₀ _ radix_q.ne']
  change rat (⌊(x:ℚ)⌋) = _
  rw [Int.floor_intCast]

theorem invoice (P : Vane.Pane) (p : Meter.Grid)
    (hx : rat (Quick.down P.e.weights.low) = P.e.weights.low)
    (hy : rat (Quick.down P.e.weights.high) = P.e.weights.high) :
    Shifted.bill (values p) P ≤ rat (due (Meter.rate P) p) := by
  unfold Shifted.bill Meter.due Meter.rate
  simp only [List.map_map,Function.comp_def]
  refine due_le (fun z _ => le_up z.2) ?_
  intro z _
  rw [price_eq,hx,hy]

theorem invoice_patch (B : Patch) (p : Meter.Grid) (g : Base) :
    Shifted.bill (values p) (B.pane g) ≤ rat (due (Meter.rate (B.pane g)) p) :=
  invoice _ _ (down_rat (B.point g).angle.a) (down_rat (B.point g).angle.b)

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
