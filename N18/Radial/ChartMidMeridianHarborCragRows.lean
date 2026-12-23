import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine25854
import N18.Radial.ChartLatitudeFluxLine25855
import N18.Radial.ChartLatitudeFluxLine25856
import N18.Radial.ChartLatitudeFluxLine25857
import N18.Radial.ChartLatitudeFluxLine25858
import N18.Radial.ChartLatitudeFluxLine25859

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

namespace HarborCragRows

def table : Harbor.Sheet :=
  Line25854.data ++
  Line25855.data ++
  Line25856.data ++
  Line25857.data ++
  Line25858.data ++
  Line25859.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((h|h)|h)|h)|h)|h
  · exact Linear.valid Line25854.accepted _ h
  · exact Linear.valid Line25855.accepted _ h
  · exact Linear.valid Line25856.accepted _ h
  · exact Linear.valid Line25857.accepted _ h
  · exact Linear.valid Line25858.accepted _ h
  · exact Linear.valid Line25859.accepted _ h

end HarborCragRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
