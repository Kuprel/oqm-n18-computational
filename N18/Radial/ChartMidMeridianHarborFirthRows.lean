import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine25735
import N18.Radial.ChartLatitudeFluxLine25736
import N18.Radial.ChartLatitudeFluxLine25737
import N18.Radial.ChartLatitudeFluxLine25738
import N18.Radial.ChartLatitudeFluxLine25739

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

namespace HarborFirthRows

def table : Harbor.Sheet :=
  Line25735.data ++
  Line25736.data ++
  Line25737.data ++
  Line25738.data ++
  Line25739.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with (((h|h)|h)|h)|h
  · exact Linear.valid Line25735.accepted _ h
  · exact Linear.valid Line25736.accepted _ h
  · exact Linear.valid Line25737.accepted _ h
  · exact Linear.valid Line25738.accepted _ h
  · exact Linear.valid Line25739.accepted _ h

end HarborFirthRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
