import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine13969
import N18.Radial.ChartLatitudeFluxLine13970
import N18.Radial.ChartLatitudeFluxLine13954
import N18.Radial.ChartLatitudeFluxLine13955
import N18.Radial.ChartLatitudeFluxLine13971
import N18.Radial.ChartLatitudeFluxLine13972
import N18.Radial.ChartLatitudeFluxLine20120
import N18.Radial.ChartLatitudeFluxLine20121
import N18.Radial.ChartLatitudeFluxLine20122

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

namespace HarborWakeRows

def table : Harbor.Sheet :=
  Line13969.data ++
  Line13970.data ++
  Line13954.data ++
  Line13955.data ++
  Line13971.data ++
  Line13972.data ++
  Line20120.data ++
  Line20121.data ++
  Line20122.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact Linear.valid Line13969.accepted _ h
  · exact Linear.valid Line13970.accepted _ h
  · exact Linear.valid Line13954.accepted _ h
  · exact Linear.valid Line13955.accepted _ h
  · exact Linear.valid Line13971.accepted _ h
  · exact Linear.valid Line13972.accepted _ h
  · exact Linear.valid Line20120.accepted _ h
  · exact Linear.valid Line20121.accepted _ h
  · exact Linear.valid Line20122.accepted _ h

end HarborWakeRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
