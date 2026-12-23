import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine25784
import N18.Radial.ChartLatitudeFluxLine25785
import N18.Radial.ChartLatitudeFluxLine25786
import N18.Radial.ChartLatitudeFluxLine25787
import N18.Radial.ChartLatitudeFluxLine25788
import N18.Radial.ChartLatitudeFluxLine25764
import N18.Radial.ChartLatitudeFluxLine25765
import N18.Radial.ChartLatitudeFluxLine25766
import N18.Radial.ChartLatitudeFluxLine25767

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

namespace HarborWeirRows

def table : Harbor.Sheet :=
  Line25784.data ++
  Line25785.data ++
  Line25786.data ++
  Line25787.data ++
  Line25788.data ++
  Line25764.data ++
  Line25765.data ++
  Line25766.data ++
  Line25767.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
  · exact Linear.valid Line25784.accepted _ h
  · exact Linear.valid Line25785.accepted _ h
  · exact Linear.valid Line25786.accepted _ h
  · exact Linear.valid Line25787.accepted _ h
  · exact Linear.valid Line25788.accepted _ h
  · exact Linear.valid Line25764.accepted _ h
  · exact Linear.valid Line25765.accepted _ h
  · exact Linear.valid Line25766.accepted _ h
  · exact Linear.valid Line25767.accepted _ h

end HarborWeirRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
