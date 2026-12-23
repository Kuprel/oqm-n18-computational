import N18.Radial.ChartFirstInlandRows
import N18.Radial.ChartFirstInlandComplete
import N18.Radial.ChartFirstInlandLayer151C1000
import N18.Radial.ChartFirstInlandLayer151C1500
import N18.Radial.ChartFirstInlandLayer151C2000
import N18.Radial.ChartFirstInlandLayer151C2500
import N18.Radial.ChartFirstInlandLayer151C3000
import N18.Radial.ChartFirstInlandLayer151C4000
import N18.Radial.ChartFirstInlandLayer151C5000
import N18.Radial.ChartFirstInlandLayer151C6000
import N18.Radial.ChartFirstInlandLayer151C7500
import N18.Radial.ChartFirstInlandLayer151C9000
import N18.Radial.ChartFirstInlandLayer151C12000
import N18.Radial.ChartFirstInlandLayer151C15000
import N18.Radial.ChartFirstInlandLayer151C18000
import N18.Radial.ChartFirstInlandLayer151C24000
import N18.Radial.ChartFirstInlandLayer151C30000
import N18.Radial.ChartFirstInlandLayer151C36000
import N18.Radial.ChartFirstInlandLayer151C42000
import N18.Radial.ChartFirstInlandLayer151C54000

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Shallow
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem band151 : Done 999685 999815 1000 60000 :=
  (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across Layer151C1000.done Layer151C1500.done) Layer151C2000.done) Layer151C2500.done) Layer151C3000.done) Layer151C4000.done) Layer151C5000.done) Layer151C6000.done) Layer151C7500.done) Layer151C9000.done) Layer151C12000.done) Layer151C15000.done) Layer151C18000.done) Layer151C24000.done) Layer151C30000.done) Layer151C36000.done) Layer151C42000.done) Layer151C54000.done)

theorem through151 : Done 999685 1000000 1000 60000 :=
  above band151 Terminal.allBias

theorem rows151 : Rows 999685 := untilTilt through151

end Chart.First.Inland.Shallow
end
end N18.Interpolation.LabelLaw.Ball
