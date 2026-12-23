import N18.Radial.ChartFirstInlandRun2991
import N18.Radial.ChartFirstInlandSweep33
import N18.Radial.ChartFirstInlandSweep34
import N18.Radial.ChartFirstInlandSweep35

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from6000 : Done 999815 1000000 6000 60000 :=
  across (above Sweep35.done (above Sweep34.done Sweep33.done)) from12000

theorem run1771 : Covers 1771 7804 := row from6000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
