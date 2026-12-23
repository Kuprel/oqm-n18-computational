import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine25765
import N18.Radial.ChartLatitudeFluxLine25766
import N18.Radial.ChartLatitudeFluxLine25767
import N18.Radial.ChartLatitudeFluxLine25789
import N18.Radial.ChartLatitudeFluxLine25790
import N18.Radial.ChartLatitudeFluxLine25791
import N18.Radial.ChartLatitudeFluxLine25792
import N18.Radial.ChartLatitudeFluxLine25793
import N18.Radial.ChartLatitudeFluxLine25794
import N18.Radial.ChartLatitudeFluxLine25795
import N18.Radial.ChartLatitudeFluxLine25796
import N18.Radial.ChartLatitudeFluxLine25797
import N18.Radial.ChartLatitudeFluxLine25798
import N18.Radial.ChartLatitudeFluxLine25799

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

namespace HarborLockRows

def table : Harbor.Sheet :=
  Line25765.data ++
  Line25766.data ++
  Line25767.data ++
  Line25789.data ++
  Line25790.data ++
  Line25791.data ++
  Line25792.data ++
  Line25793.data ++
  Line25794.data ++
  Line25795.data ++
  Line25796.data ++
  Line25797.data ++
  Line25798.data ++
  Line25799.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
  · exact Linear.valid Line25765.accepted _ h
  · exact Linear.valid Line25766.accepted _ h
  · exact Linear.valid Line25767.accepted _ h
  · exact Linear.valid Line25789.accepted _ h
  · exact Linear.valid Line25790.accepted _ h
  · exact Linear.valid Line25791.accepted _ h
  · exact Linear.valid Line25792.accepted _ h
  · exact Linear.valid Line25793.accepted _ h
  · exact Linear.valid Line25794.accepted _ h
  · exact Linear.valid Line25795.accepted _ h
  · exact Linear.valid Line25796.accepted _ h
  · exact Linear.valid Line25797.accepted _ h
  · exact Linear.valid Line25798.accepted _ h
  · exact Linear.valid Line25799.accepted _ h

end HarborLockRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
