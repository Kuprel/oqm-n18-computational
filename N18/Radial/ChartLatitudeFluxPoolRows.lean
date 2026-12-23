import N18.Radial.ChartLatitudeFluxRillRows
import N18.Radial.ChartLatitudeFluxLine13811
import N18.Radial.ChartLatitudeFluxLine13812
import N18.Radial.ChartLatitudeFluxLine13813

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

namespace PoolRows

def table : List FareRow :=
  RillRows.table ++
    Line13811.data.map byHeight ++
    Line13812.data.map byHeight ++
    Line13813.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact RillRows.valid _ h
  · exact Line13811.valid _ h
  · exact Line13812.valid _ h
  · exact Line13813.valid _ h

end PoolRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
