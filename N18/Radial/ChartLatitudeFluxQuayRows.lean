import N18.Radial.ChartLatitudeFluxMarinaRows
import N18.Radial.ChartLatitudeFluxLine20114
import N18.Radial.ChartLatitudeFluxLine20115
import N18.Radial.ChartLatitudeFluxLine20116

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

namespace QuayRows

def table : List FareRow :=
  MarinaRows.table ++
    Line20114.data.map byHeight ++
    Line20115.data.map byHeight ++
    Line20116.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact MarinaRows.valid _ h
  · exact Line20114.valid _ h
  · exact Line20115.valid _ h
  · exact Line20116.valid _ h

end QuayRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
