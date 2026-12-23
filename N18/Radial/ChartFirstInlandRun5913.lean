import N18.Radial.ChartFirstInlandRun6418
import N18.Radial.ChartFirstInlandSweep18
import N18.Radial.ChartFirstInlandSweep19
import N18.Radial.ChartFirstInlandSweep20

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from36000 : Done 999815 1000000 36000 60000 :=
  across (above Sweep20.done (above Sweep18.done Sweep19.done)) from42000

theorem run5913 : Covers 5913 7804 := row from36000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
