import N18.Radial.ChartFirstInlandRun5913
import N18.Radial.ChartFirstInlandSweep21
import N18.Radial.ChartFirstInlandSweep22
import N18.Radial.ChartFirstInlandSweep23

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem from30000 : Done 999815 1000000 30000 60000 :=
  across (above Sweep23.done (above Sweep22.done Sweep21.done)) from36000

theorem run5259 : Covers 5259 7804 := row from30000 (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
