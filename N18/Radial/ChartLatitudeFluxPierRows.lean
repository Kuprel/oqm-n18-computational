import N18.Radial.ChartLatitudeFluxQuayRows
import N18.Radial.ChartLatitudeFluxLine20176
import N18.Radial.ChartLatitudeFluxLine20177
import N18.Radial.ChartLatitudeFluxLine20178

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

namespace PierRows

def table : List FareRow :=
  QuayRows.table ++
    Line20176.data.map byHeight ++
    Line20177.data.map byHeight ++
    Line20178.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact QuayRows.valid _ h
  · exact Line20176.valid _ h
  · exact Line20177.valid _ h
  · exact Line20178.valid _ h

end PierRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
