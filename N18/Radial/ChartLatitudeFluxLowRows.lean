import N18.Radial.ChartLatitudeFluxLine13454
import N18.Radial.ChartLatitudeFluxLine13455
import N18.Radial.ChartLatitudeFluxFieldRows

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

namespace LowRows

def table : List FareRow :=
  Line13454.data.map byHeight ++
    Line13455.data.map byHeight ++
    FieldRows.table

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((h|h)|h)
  · exact Line13454.valid _ h
  · exact Line13455.valid _ h
  · exact FieldRows.valid _ h

end LowRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
