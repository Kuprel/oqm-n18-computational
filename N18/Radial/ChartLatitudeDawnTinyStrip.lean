import N18.Radial.ChartLatitudeRise1301
import N18.Radial.ChartLatitudeRise1300
import N18.Radial.ChartLatitudeRise1236
import N18.Radial.ChartLatitudeRise1226
import N18.Radial.ChartLatitudeRise1219

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem tiny50 : Done 999950 1000000 2 100 :=
  (across (across (across (across Rise1301.done Rise1300.done) Rise1236.done) Rise1226.done) Rise1219.done)

end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball
