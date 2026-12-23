import N18.Radial.ChartLatitudeFluxCreekRows
import N18.Radial.ChartLatitudeFluxLine13884
import N18.Radial.ChartLatitudeFluxLine13885
import N18.Radial.ChartLatitudeFluxLine13886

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

namespace BrookRows

def table : List FareRow :=
  CreekRows.table ++
    Line13884.data.map byHeight ++
    Line13885.data.map byHeight ++
    Line13886.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact CreekRows.valid _ h
  · exact Line13884.valid _ h
  · exact Line13885.valid _ h
  · exact Line13886.valid _ h

end BrookRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
