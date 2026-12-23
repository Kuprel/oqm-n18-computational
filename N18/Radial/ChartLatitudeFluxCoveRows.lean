import N18.Radial.ChartLatitudeFluxLowRows
import N18.Radial.ChartLatitudeFluxLine13969
import N18.Radial.ChartLatitudeFluxLine13970
import N18.Radial.ChartLatitudeFluxLine13954
import N18.Radial.ChartLatitudeFluxLine13955
import N18.Radial.ChartLatitudeFluxLine13971
import N18.Radial.ChartLatitudeFluxLine13972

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

namespace CoveRows

def table : List FareRow :=
  LowRows.table ++
    Line13969.data.map byHeight ++
    Line13970.data.map byHeight ++
    Line13954.data.map byHeight ++
    Line13955.data.map byHeight ++
    Line13971.data.map byHeight ++
    Line13972.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((((h|h)|h)|h)|h)|h)|h)
  · exact LowRows.valid _ h
  · exact Line13969.valid _ h
  · exact Line13970.valid _ h
  · exact Line13954.valid _ h
  · exact Line13955.valid _ h
  · exact Line13971.valid _ h
  · exact Line13972.valid _ h

end CoveRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
