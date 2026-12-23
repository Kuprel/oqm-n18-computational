import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine20290
import N18.Radial.ChartLatitudeFluxLine24490
import N18.Radial.ChartLatitudeFluxLine24491
import N18.Radial.ChartLatitudeFluxLine24492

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

namespace HarborDuneRows

def table : Harbor.Sheet :=
  Line20290.data ++
  Line24490.data ++
  Line24491.data ++
  Line24492.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((h|h)|h)|h
  · exact Linear.valid Line20290.accepted _ h
  · exact Linear.valid Line24490.accepted _ h
  · exact Linear.valid Line24491.accepted _ h
  · exact Linear.valid Line24492.accepted _ h

end HarborDuneRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
