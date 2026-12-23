import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine20178
import N18.Radial.ChartLatitudeFluxLine20286
import N18.Radial.ChartLatitudeFluxLine20287
import N18.Radial.ChartLatitudeFluxLine20288
import N18.Radial.ChartLatitudeFluxLine20289
import N18.Radial.ChartLatitudeFluxLine20290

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

namespace HarborSoundingRows

def table : Harbor.Sheet :=
  Line20178.data ++
  Line20286.data ++
  Line20287.data ++
  Line20288.data ++
  Line20289.data ++
  Line20290.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((((h|h)|h)|h)|h)|h)
  · exact Linear.valid Line20178.accepted _ h
  · exact Linear.valid Line20286.accepted _ h
  · exact Linear.valid Line20287.accepted _ h
  · exact Linear.valid Line20288.accepted _ h
  · exact Linear.valid Line20289.accepted _ h
  · exact Linear.valid Line20290.accepted _ h

end HarborSoundingRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
