import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine24595
import N18.Radial.ChartLatitudeFluxLine24844
import N18.Radial.ChartLatitudeFluxLine24845
import N18.Radial.ChartLatitudeFluxLine24846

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

namespace HarborFloeRows

def table : Harbor.Sheet :=
  Line24595.data ++
  Line24844.data ++
  Line24845.data ++
  Line24846.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((h|h)|h)|h
  · exact Linear.valid Line24595.accepted _ h
  · exact Linear.valid Line24844.accepted _ h
  · exact Linear.valid Line24845.accepted _ h
  · exact Linear.valid Line24846.accepted _ h

end HarborFloeRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
