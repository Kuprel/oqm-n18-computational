import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine20174
import N18.Radial.ChartLatitudeFluxLine20013
import N18.Radial.ChartLatitudeFluxLine20014
import N18.Radial.ChartLatitudeFluxLine20062
import N18.Radial.ChartLatitudeFluxLine20063
import N18.Radial.ChartLatitudeFluxLine20064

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

namespace HarborLagoonRows

def table : Harbor.Sheet :=
  Line20174.data ++
  Line20013.data ++
  Line20014.data ++
  Line20062.data ++
  Line20063.data ++
  Line20064.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((((h|h)|h)|h)|h)|h)
  · exact Linear.valid Line20174.accepted _ h
  · exact Linear.valid Line20013.accepted _ h
  · exact Linear.valid Line20014.accepted _ h
  · exact Linear.valid Line20062.accepted _ h
  · exact Linear.valid Line20063.accepted _ h
  · exact Linear.valid Line20064.accepted _ h

end HarborLagoonRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
