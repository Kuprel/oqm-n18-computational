import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine20121
import N18.Radial.ChartLatitudeFluxLine20122
import N18.Radial.ChartLatitudeFluxLine20174
import N18.Radial.ChartLatitudeFluxLine20013
import N18.Radial.ChartLatitudeFluxLine20014
import N18.Radial.ChartLatitudeFluxLine20062
import N18.Radial.ChartLatitudeFluxLine20063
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

namespace HarborMarinaRows

def table : Harbor.Sheet :=
  Line20121.data ++
  Line20122.data ++
  Line20174.data ++
  Line20013.data ++
  Line20014.data ++
  Line20062.data ++
  Line20063.data ++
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
  rcases hq with (((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact Linear.valid Line20121.accepted _ h
  · exact Linear.valid Line20122.accepted _ h
  · exact Linear.valid Line20174.accepted _ h
  · exact Linear.valid Line20013.accepted _ h
  · exact Linear.valid Line20014.accepted _ h
  · exact Linear.valid Line20062.accepted _ h
  · exact Linear.valid Line20063.accepted _ h
  · exact Linear.valid Line20064.accepted _ h
  · exact Linear.valid Line20114.accepted _ h
  · exact Linear.valid Line20115.accepted _ h
  · exact Linear.valid Line20116.accepted _ h
  · exact Linear.valid Line20176.accepted _ h
  · exact Linear.valid Line20177.accepted _ h
  · exact Linear.valid Line20178.accepted _ h

end HarborMarinaRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
