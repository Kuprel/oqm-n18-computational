import N18.Radial.ChartFirstInlandRun5259
import N18.Radial.ChartFirstInlandSweep24
import N18.Radial.ChartFirstInlandSweep25
import N18.Radial.ChartFirstInlandSweep26

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from24000 : Done 999815 1000000 24000 60000 :=
  across (above Sweep26.done (above Sweep25.done Sweep24.done)) from30000

theorem run4605 : Covers 4605 7804 := row from24000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
