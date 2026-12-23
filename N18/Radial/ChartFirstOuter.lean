import N18.Radial.ChartFirstOuter0
import N18.Radial.ChartFirstOuter1
import N18.Radial.ChartFirstOuter2
import N18.Radial.ChartFirstOuter3

namespace N18.Interpolation.LabelLaw.Ball.Chart.First
open N18.Radial

namespace BlockOuter

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem result : Curvature.OuterFirst :=
  Pool.finishOuter
    BlockOuter0.result
    BlockOuter1.result
    BlockOuter2.result
    BlockOuter3.result

end BlockOuter
end N18.Interpolation.LabelLaw.Ball.Chart.First
