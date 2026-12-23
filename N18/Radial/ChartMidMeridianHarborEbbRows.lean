import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine24594
import N18.Radial.ChartLatitudeFluxLine24595

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1150000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace HarborEbbRows

def table : Harbor.Sheet :=
  Line24594.data ++
  Line24595.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with h|h
  · exact Linear.valid Line24594.accepted _ h
  · exact Linear.valid Line24595.accepted _ h

end HarborEbbRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
