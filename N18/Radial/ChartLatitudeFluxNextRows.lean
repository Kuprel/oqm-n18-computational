import N18.Radial.ChartLatitudeFluxDeltaRows
import N18.Radial.ChartLatitudeFluxLine13388
import N18.Radial.ChartLatitudeFluxLine13390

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

namespace NextRows

def table : List FareRow :=
  Line13388.data.map byHeight ++ DeltaRows.table ++ Line13390.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (h|h)|h
  · exact Line13388.valid _ h
  · exact DeltaRows.valid _ h
  · exact Line13390.valid _ h

end NextRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
