import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine24492
import N18.Radial.ChartLatitudeFluxLine24493
import N18.Radial.ChartLatitudeFluxLine24494
import N18.Radial.ChartLatitudeFluxLine24495
import N18.Radial.ChartLatitudeFluxLine24496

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

namespace HarborSpitRows

def table : Harbor.Sheet :=
  Line24492.data ++
  Line24493.data ++
  Line24494.data ++
  Line24495.data ++
  Line24496.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)|h
  · exact Linear.valid Line24492.accepted _ h
  · exact Linear.valid Line24493.accepted _ h
  · exact Linear.valid Line24494.accepted _ h
  · exact Linear.valid Line24495.accepted _ h
  · exact Linear.valid Line24496.accepted _ h

end HarborSpitRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
