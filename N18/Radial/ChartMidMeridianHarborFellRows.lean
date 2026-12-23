import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine25834
import N18.Radial.ChartLatitudeFluxLine25835
import N18.Radial.ChartLatitudeFluxLine25836
import N18.Radial.ChartLatitudeFluxLine25837
import N18.Radial.ChartLatitudeFluxLine25838
import N18.Radial.ChartLatitudeFluxLine25839
import N18.Radial.ChartLatitudeFluxLine25840
import N18.Radial.ChartLatitudeFluxLine25841
import N18.Radial.ChartLatitudeFluxLine25744
import N18.Radial.ChartLatitudeFluxLine25745
import N18.Radial.ChartLatitudeFluxLine25746
import N18.Radial.ChartLatitudeFluxLine25747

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

namespace HarborFellRows

def table : Harbor.Sheet :=
  Line25834.data ++
  Line25835.data ++
  Line25836.data ++
  Line25837.data ++
  Line25838.data ++
  Line25839.data ++
  Line25840.data ++
  Line25841.data ++
  Line25744.data ++
  Line25745.data ++
  Line25746.data ++
  Line25747.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
  · exact Linear.valid Line25834.accepted _ h
  · exact Linear.valid Line25835.accepted _ h
  · exact Linear.valid Line25836.accepted _ h
  · exact Linear.valid Line25837.accepted _ h
  · exact Linear.valid Line25838.accepted _ h
  · exact Linear.valid Line25839.accepted _ h
  · exact Linear.valid Line25840.accepted _ h
  · exact Linear.valid Line25841.accepted _ h
  · exact Linear.valid Line25744.accepted _ h
  · exact Linear.valid Line25745.accepted _ h
  · exact Linear.valid Line25746.accepted _ h
  · exact Linear.valid Line25747.accepted _ h

end HarborFellRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
