import N18.Radial.ChartLatitudeFluxBendRows
import N18.Radial.ChartLatitudeFluxLine13742
import N18.Radial.ChartLatitudeFluxLine13743
import N18.Radial.ChartLatitudeFluxLine13744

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

namespace RillRows

def table : List FareRow :=
  BendRows.table ++
    Line13742.data.map byHeight ++
    Line13743.data.map byHeight ++
    Line13744.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact BendRows.valid _ h
  · exact Line13742.valid _ h
  · exact Line13743.valid _ h
  · exact Line13744.valid _ h

end RillRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
