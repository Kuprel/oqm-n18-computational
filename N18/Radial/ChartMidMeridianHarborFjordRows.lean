import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine24845
import N18.Radial.ChartLatitudeFluxLine24846
import N18.Radial.ChartLatitudeFluxLine25724
import N18.Radial.ChartLatitudeFluxLine25725
import N18.Radial.ChartLatitudeFluxLine25726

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

namespace HarborFjordRows

def table : Harbor.Sheet :=
  Line24845.data ++
  Line24846.data ++
  Line25724.data ++
  Line25725.data ++
  Line25726.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)|h
  · exact Linear.valid Line24845.accepted _ h
  · exact Linear.valid Line24846.accepted _ h
  · exact Linear.valid Line25724.accepted _ h
  · exact Linear.valid Line25725.accepted _ h
  · exact Linear.valid Line25726.accepted _ h

end HarborFjordRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
