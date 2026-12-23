import N18.Radial.ChartFirstInlandRows
import N18.Radial.ChartFirstInlandStratum151
import N18.Radial.ChartFirstInlandLayer150C1000
import N18.Radial.ChartFirstInlandLayer150C1500
import N18.Radial.ChartFirstInlandLayer150C2000
import N18.Radial.ChartFirstInlandLayer150C2500
import N18.Radial.ChartFirstInlandLayer150C3000
import N18.Radial.ChartFirstInlandLayer150C4000
import N18.Radial.ChartFirstInlandLayer150C5000
import N18.Radial.ChartFirstInlandLayer150C6000
import N18.Radial.ChartFirstInlandLayer150C7500
import N18.Radial.ChartFirstInlandLayer150C9000
import N18.Radial.ChartFirstInlandLayer150C12000
import N18.Radial.ChartFirstInlandLayer150C15000
import N18.Radial.ChartFirstInlandLayer150C18000
import N18.Radial.ChartFirstInlandLayer150C24000
import N18.Radial.ChartFirstInlandLayer150C30000
import N18.Radial.ChartFirstInlandLayer150C36000
import N18.Radial.ChartFirstInlandLayer150C42000
import N18.Radial.ChartFirstInlandLayer150C48000

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Shallow
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem band150 : Done 999450 999685 1000 60000 :=
  (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across Layer150C1000.done Layer150C1500.done) Layer150C2000.done) Layer150C2500.done) Layer150C3000.done) Layer150C4000.done) Layer150C5000.done) Layer150C6000.done) Layer150C7500.done) Layer150C9000.done) Layer150C12000.done) Layer150C15000.done) Layer150C18000.done) Layer150C24000.done) Layer150C30000.done) Layer150C36000.done) Layer150C42000.done) Layer150C48000.done)

theorem through150 : Done 999450 1000000 1000 60000 :=
  above band150 through151

theorem rows150 : Rows 999450 := untilTilt through150

end Chart.First.Inland.Shallow
end
end N18.Interpolation.LabelLaw.Ball
