import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine20064
import N18.Radial.ChartLatitudeFluxLine20114
import N18.Radial.ChartLatitudeFluxLine20115
import N18.Radial.ChartLatitudeFluxLine20116
import N18.Radial.ChartLatitudeFluxLine20176
import N18.Radial.ChartLatitudeFluxLine20177
import N18.Radial.ChartLatitudeFluxLine20178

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

namespace HarborChannelRows

def table : Harbor.Sheet :=
  Line20064.data ++
  Line20114.data ++
  Line20115.data ++
  Line20116.data ++
  Line20176.data ++
  Line20177.data ++
  Line20178.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((((h|h)|h)|h)|h)|h)|h)
  · exact Linear.valid Line20064.accepted _ h
  · exact Linear.valid Line20114.accepted _ h
  · exact Linear.valid Line20115.accepted _ h
  · exact Linear.valid Line20116.accepted _ h
  · exact Linear.valid Line20176.accepted _ h
  · exact Linear.valid Line20177.accepted _ h
  · exact Linear.valid Line20178.accepted _ h

end HarborChannelRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
