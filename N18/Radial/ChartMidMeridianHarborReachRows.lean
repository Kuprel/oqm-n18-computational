import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine13811
import N18.Radial.ChartLatitudeFluxLine13812
import N18.Radial.ChartLatitudeFluxLine13813
import N18.Radial.ChartLatitudeFluxLine13849
import N18.Radial.ChartLatitudeFluxLine13850
import N18.Radial.ChartLatitudeFluxLine13851
import N18.Radial.ChartLatitudeFluxLine13884
import N18.Radial.ChartLatitudeFluxLine13885
import N18.Radial.ChartLatitudeFluxLine13886
import N18.Radial.ChartLatitudeFluxLine13913
import N18.Radial.ChartLatitudeFluxLine13914
import N18.Radial.ChartLatitudeFluxLine13915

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

namespace HarborReachRows

def table : Harbor.Sheet :=
  Line13811.data ++
  Line13812.data ++
  Line13813.data ++
  Line13849.data ++
  Line13850.data ++
  Line13851.data ++
  Line13884.data ++
  Line13885.data ++
  Line13886.data ++
  Line13913.data ++
  Line13914.data ++
  Line13915.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
  · exact Linear.valid Line13811.accepted _ h
  · exact Linear.valid Line13812.accepted _ h
  · exact Linear.valid Line13813.accepted _ h
  · exact Linear.valid Line13849.accepted _ h
  · exact Linear.valid Line13850.accepted _ h
  · exact Linear.valid Line13851.accepted _ h
  · exact Linear.valid Line13884.accepted _ h
  · exact Linear.valid Line13885.accepted _ h
  · exact Linear.valid Line13886.accepted _ h
  · exact Linear.valid Line13913.accepted _ h
  · exact Linear.valid Line13914.accepted _ h
  · exact Linear.valid Line13915.accepted _ h

end HarborReachRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
