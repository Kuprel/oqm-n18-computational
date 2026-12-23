import N18.Radial.ChartLatitudeFluxHillRows
import N18.Radial.ChartLatitudeFluxLine20013
import N18.Radial.ChartLatitudeFluxLine20014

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

namespace HarborRows

def table : List FareRow :=
  HillRows.table ++
    Line20013.data.map byHeight ++
    Line20014.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((h|h)|h)
  · exact HillRows.valid _ h
  · exact Line20013.valid _ h
  · exact Line20014.valid _ h

end HarborRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
