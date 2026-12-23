import N18.Radial.ChartLatitudeFluxPoolRows
import N18.Radial.ChartLatitudeFluxLine13849
import N18.Radial.ChartLatitudeFluxLine13850
import N18.Radial.ChartLatitudeFluxLine13851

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

namespace CreekRows

def table : List FareRow :=
  PoolRows.table ++
    Line13849.data.map byHeight ++
    Line13850.data.map byHeight ++
    Line13851.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact PoolRows.valid _ h
  · exact Line13849.valid _ h
  · exact Line13850.valid _ h
  · exact Line13851.valid _ h

end CreekRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
