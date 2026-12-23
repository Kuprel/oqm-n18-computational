import N18.Radial.ChartLatitudeFluxNextRows
import N18.Radial.ChartLatitudeFluxLine13439
import N18.Radial.ChartLatitudeFluxLine13440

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

namespace FieldRows

def table : List FareRow :=
  NextRows.table ++
    Line13439.data.map byHeight ++
    Line13440.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((h|h)|h)
  · exact NextRows.valid _ h
  · exact Line13439.valid _ h
  · exact Line13440.valid _ h

end FieldRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
