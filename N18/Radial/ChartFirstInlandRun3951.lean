import N18.Radial.ChartFirstInlandRun4605
import N18.Radial.ChartFirstInlandSweep27
import N18.Radial.ChartFirstInlandSweep28
import N18.Radial.ChartFirstInlandSweep29

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from18000 : Done 999815 1000000 18000 60000 :=
  across (above Sweep29.done (above Sweep28.done Sweep27.done)) from24000

theorem run3951 : Covers 3951 7804 := row from18000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
