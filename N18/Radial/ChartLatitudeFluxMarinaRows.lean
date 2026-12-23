import N18.Radial.ChartLatitudeFluxHarborRows
import N18.Radial.ChartLatitudeFluxLine20062
import N18.Radial.ChartLatitudeFluxLine20063
import N18.Radial.ChartLatitudeFluxLine20064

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

namespace MarinaRows

def table : List FareRow :=
  HarborRows.table ++
    Line20062.data.map byHeight ++
    Line20063.data.map byHeight ++
    Line20064.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact HarborRows.valid _ h
  · exact Line20062.valid _ h
  · exact Line20063.valid _ h
  · exact Line20064.valid _ h

end MarinaRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
