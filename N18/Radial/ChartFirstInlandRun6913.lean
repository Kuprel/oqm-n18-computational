import N18.Radial.ChartFirstInlandRun7408
import N18.Radial.ChartFirstInlandSweep10
import N18.Radial.ChartFirstInlandSweep11
import N18.Radial.ChartFirstInlandSweep12
import N18.Radial.ChartFirstInlandSweep13

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from48000 : Done 999815 1000000 48000 60000 :=
  across (above Sweep10.done (above Sweep11.done (across Sweep13.done Sweep12.done))) east

theorem run6913 : Covers 6913 7804 := row from48000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
