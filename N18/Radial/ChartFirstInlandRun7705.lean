import N18.Radial.ChartFirstInlandTerminal
import N18.Radial.ChartFirstInlandSweep1
import N18.Radial.ChartFirstInlandSweep2
import N18.Radial.ChartFirstInlandSweep3
import N18.Radial.ChartFirstInlandSweep4
import N18.Radial.ChartFirstInlandSweep5

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem polar : Done 999988 1000000 58500 60000 :=
  above (lift Sweep2.accepted) Sweep3.done

theorem outer : Done 999815 999910 54000 60000 :=
  above (lift Sweep1.accepted) Sweep5.done

theorem top : Done 999815 1000000 58500 60000 :=
  above (restrict outer (by decide) (by decide))
    (above (restrict Sweep4.done (by decide) (by decide)) polar)

theorem run7705 : Covers 7705 7804 := row top (by decide +kernel)

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
