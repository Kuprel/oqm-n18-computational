import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine25744
import N18.Radial.ChartLatitudeFluxLine25745
import N18.Radial.ChartLatitudeFluxLine25746
import N18.Radial.ChartLatitudeFluxLine25747
import N18.Radial.ChartLatitudeFluxLine25748
import N18.Radial.ChartLatitudeFluxLine25749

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

namespace HarborLochRows

def table : Harbor.Sheet :=
  Line25744.data ++
  Line25745.data ++
  Line25746.data ++
  Line25747.data ++
  Line25748.data ++
  Line25749.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((h|h)|h)|h)|h)|h
  · exact Linear.valid Line25744.accepted _ h
  · exact Linear.valid Line25745.accepted _ h
  · exact Linear.valid Line25746.accepted _ h
  · exact Linear.valid Line25747.accepted _ h
  · exact Linear.valid Line25748.accepted _ h
  · exact Linear.valid Line25749.accepted _ h

end HarborLochRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
