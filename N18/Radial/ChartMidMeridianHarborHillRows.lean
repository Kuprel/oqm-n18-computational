import N18.Radial.ChartMidMeridianHarborScout
import N18.Radial.ChartLatitudeFluxLine23754
import N18.Radial.ChartLatitudeFluxLine23755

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

namespace HarborHillRows

def table : Harbor.Sheet :=
  Line23754.data ++
  Line23755.data

theorem valid : ∀ q ∈ table, Paid q := by
  intro q hq
  simp only [table,List.mem_append] at hq
  rcases hq with h|h
  · exact Linear.valid Line23754.accepted _ h
  · exact Linear.valid Line23755.accepted _ h

end HarborHillRows
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
