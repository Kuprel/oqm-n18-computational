import N18.Radial.ChartFirstInlandRun6913
import N18.Radial.ChartFirstInlandSweep14
import N18.Radial.ChartFirstInlandSweep15
import N18.Radial.ChartFirstInlandSweep16
import N18.Radial.ChartFirstInlandSweep17

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from42000 : Done 999815 1000000 42000 60000 :=
  across (above Sweep16.done (above Sweep15.done (across Sweep17.done Sweep14.done))) from48000

theorem run6418 : Covers 6418 7804 := row from42000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
