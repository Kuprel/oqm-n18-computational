import N18.Radial.ChartFirstInlandRun3951
import N18.Radial.ChartFirstInlandSweep30
import N18.Radial.ChartFirstInlandSweep31
import N18.Radial.ChartFirstInlandSweep32

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from12000 : Done 999815 1000000 12000 60000 :=
  across (above Sweep32.done (above Sweep31.done Sweep30.done)) from18000

theorem run2991 : Covers 2991 7804 := row from12000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
