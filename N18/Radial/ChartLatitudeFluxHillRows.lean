import N18.Radial.ChartLatitudeFluxBridgeRows
import N18.Radial.ChartLatitudeFluxLine13537
import N18.Radial.ChartLatitudeFluxLine13538
import N18.Radial.ChartLatitudeFluxLine13539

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

namespace HillRows

def table : List FareRow :=
  BridgeRows.table ++
    Line13537.data.map byHeight ++
    Line13538.data.map byHeight ++
    Line13539.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact BridgeRows.valid _ h
  · exact Line13537.valid _ h
  · exact Line13538.valid _ h
  · exact Line13539.valid _ h

end HillRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
