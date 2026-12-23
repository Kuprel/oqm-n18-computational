import N18.Radial.ChartLatitudeFluxLowRows
import N18.Radial.ChartLatitudeFluxLine13475
import N18.Radial.ChartLatitudeFluxLine13476

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace BridgeRows

def table : List FareRow :=
  LowRows.table ++
    Line13475.data.map byHeight ++
    Line13476.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((h|h)|h)
  · exact LowRows.valid _ h
  · exact Line13475.valid _ h
  · exact Line13476.valid _ h

end BridgeRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
