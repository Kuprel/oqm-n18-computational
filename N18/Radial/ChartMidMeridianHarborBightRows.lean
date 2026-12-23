import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine13913
import N18.Radial.ChartLatitudeFluxLine13914
import N18.Radial.ChartLatitudeFluxLine13915
import N18.Radial.ChartLatitudeFluxLine23204
import N18.Radial.ChartLatitudeFluxLine23205
import N18.Radial.ChartLatitudeFluxLine23206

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

namespace HarborBightRows

def table : Harbor.Sheet :=
  Line13913.data ++
  Line13914.data ++
  Line13915.data ++
  Line23204.data ++
  Line23205.data ++
  Line23206.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((h|h)|h)|h)|h)|h
  · exact Linear.valid Line13913.accepted _ h
  · exact Linear.valid Line13914.accepted _ h
  · exact Linear.valid Line13915.accepted _ h
  · exact Linear.valid Line23204.accepted _ h
  · exact Linear.valid Line23205.accepted _ h
  · exact Linear.valid Line23206.accepted _ h

end HarborBightRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
