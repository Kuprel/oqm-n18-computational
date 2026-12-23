import N18.Radial.ChartLatitudeFluxBrookRows
import N18.Radial.ChartLatitudeFluxLine13913
import N18.Radial.ChartLatitudeFluxLine13914
import N18.Radial.ChartLatitudeFluxLine13915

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

namespace StreamRows

def table : List FareRow :=
  BrookRows.table ++
    Line13913.data.map byHeight ++
    Line13914.data.map byHeight ++
    Line13915.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact BrookRows.valid _ h
  · exact Line13913.valid _ h
  · exact Line13914.valid _ h
  · exact Line13915.valid _ h

end StreamRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
