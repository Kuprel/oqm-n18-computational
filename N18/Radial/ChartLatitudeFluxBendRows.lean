import N18.Radial.ChartLatitudeFluxSlopeRows
import N18.Radial.ChartLatitudeFluxLine13688
import N18.Radial.ChartLatitudeFluxLine13689
import N18.Radial.ChartLatitudeFluxLine13690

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

namespace BendRows

def table : List FareRow :=
  SlopeRows.table ++
    Line13688.data.map byHeight ++
    Line13689.data.map byHeight ++
    Line13690.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact SlopeRows.valid _ h
  · exact Line13688.valid _ h
  · exact Line13689.valid _ h
  · exact Line13690.valid _ h

end BendRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
