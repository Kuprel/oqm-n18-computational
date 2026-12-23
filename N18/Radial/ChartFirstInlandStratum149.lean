import N18.Radial.ChartFirstInlandRows
import N18.Radial.ChartFirstInlandStratum150
import N18.Radial.ChartFirstInlandLayer149C1000
import N18.Radial.ChartFirstInlandLayer149C1500
import N18.Radial.ChartFirstInlandLayer149C2000
import N18.Radial.ChartFirstInlandLayer149C2500
import N18.Radial.ChartFirstInlandLayer149C3000
import N18.Radial.ChartFirstInlandLayer149C4000
import N18.Radial.ChartFirstInlandLayer149C5000
import N18.Radial.ChartFirstInlandLayer149C6000
import N18.Radial.ChartFirstInlandLayer149C7500
import N18.Radial.ChartFirstInlandLayer149C9000
import N18.Radial.ChartFirstInlandLayer149C12000
import N18.Radial.ChartFirstInlandLayer149C15000
import N18.Radial.ChartFirstInlandLayer149C18000
import N18.Radial.ChartFirstInlandLayer149C24000
import N18.Radial.ChartFirstInlandLayer149C30000
import N18.Radial.ChartFirstInlandLayer149C36000
import N18.Radial.ChartFirstInlandLayer149C42000
import N18.Radial.ChartFirstInlandLayer149C48000
import N18.Radial.ChartFirstInlandLayer149C54000

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Shallow
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem band149 : Done 999000 999450 1000 60000 :=
  (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across (across Layer149C1000.done Layer149C1500.done) Layer149C2000.done) Layer149C2500.done) Layer149C3000.done) Layer149C4000.done) Layer149C5000.done) Layer149C6000.done) Layer149C7500.done) Layer149C9000.done) Layer149C12000.done) Layer149C15000.done) Layer149C18000.done) Layer149C24000.done) Layer149C30000.done) Layer149C36000.done) Layer149C42000.done) Layer149C48000.done) Layer149C54000.done)

theorem through149 : Done 999000 1000000 1000 60000 :=
  above band149 through150

theorem rows149 : Rows 999000 := untilTilt through149

end Chart.First.Inland.Shallow
end
end N18.Interpolation.LabelLaw.Ball
