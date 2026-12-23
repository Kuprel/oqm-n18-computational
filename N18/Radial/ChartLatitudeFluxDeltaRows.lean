import N18.Radial.ChartLatitudeFluxLine13262
import N18.Radial.ChartLatitudeFluxLine13263
import N18.Radial.ChartLatitudeFluxLine13264
import N18.Radial.ChartLatitudeFluxLine13265
import N18.Radial.ChartLatitudeFluxCheck
import N18.Radial.ChartLatitudeFluxRun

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

namespace DeltaRows

def table : List FareRow :=
  Line13262.data.map byHeight ++ Line13263.data.map byHeight ++
    [byHeight DeltaBase.row] ++ Line13264.data.map byHeight ++ Line13265.data.map byHeight

theorem valid : ∀ q ∈ table, FareRow.valid q := by
  intro q hq
  simp only [table, List.mem_append, List.mem_singleton] at hq
  rcases hq with (((h|h)|h)|h)|h
  · exact Line13262.valid _ h
  · exact Line13263.valid _ h
  · subst q
    exact byHeight_valid DeltaBase.done separated
  · exact Line13264.valid _ h
  · exact Line13265.valid _ h

end DeltaRows

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
