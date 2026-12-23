import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine20121
import N18.Radial.ChartLatitudeFluxLine20122
import N18.Radial.ChartLatitudeFluxLine20174
import N18.Radial.ChartLatitudeFluxLine20175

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

namespace HarborSoundRows

def table : Harbor.Sheet :=
  Line20121.data ++
  Line20122.data ++
  Line20174.data ++
  Line20175.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)
  · exact Linear.valid Line20121.accepted _ h
  · exact Linear.valid Line20122.accepted _ h
  · exact Linear.valid Line20174.accepted _ h
  · exact Linear.valid Line20175.accepted _ h

end HarborSoundRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
