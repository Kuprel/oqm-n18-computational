import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine25739
import N18.Radial.ChartLatitudeFluxLine25814
import N18.Radial.ChartLatitudeFluxLine25815
import N18.Radial.ChartLatitudeFluxLine25816
import N18.Radial.ChartLatitudeFluxLine25817
import N18.Radial.ChartLatitudeFluxLine25818
import N18.Radial.ChartLatitudeFluxLine25819
import N18.Radial.ChartLatitudeFluxLine25820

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

namespace HarborSkerryRows

def table : Harbor.Sheet :=
  Line25739.data ++
  Line25814.data ++
  Line25815.data ++
  Line25816.data ++
  Line25817.data ++
  Line25818.data ++
  Line25819.data ++
  Line25820.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with ((((((h|h)|h)|h)|h)|h)|h)|h
  · exact Linear.valid Line25739.accepted _ h
  · exact Linear.valid Line25814.accepted _ h
  · exact Linear.valid Line25815.accepted _ h
  · exact Linear.valid Line25816.accepted _ h
  · exact Linear.valid Line25817.accepted _ h
  · exact Linear.valid Line25818.accepted _ h
  · exact Linear.valid Line25819.accepted _ h
  · exact Linear.valid Line25820.accepted _ h

end HarborSkerryRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
