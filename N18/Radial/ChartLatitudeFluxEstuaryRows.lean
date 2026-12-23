import N18.Radial.ChartLatitudeFluxStreamRows
import N18.Radial.ChartLatitudeFluxLine23204
import N18.Radial.ChartLatitudeFluxLine23205
import N18.Radial.ChartLatitudeFluxLine23206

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

namespace EstuaryRows

def table : List FareRow :=
  StreamRows.table ++
    Line23204.data.map byHeight ++
    Line23205.data.map byHeight ++
    Line23206.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact StreamRows.valid _ h
  · exact Line23204.valid _ h
  · exact Line23205.valid _ h
  · exact Line23206.valid _ h

end EstuaryRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
