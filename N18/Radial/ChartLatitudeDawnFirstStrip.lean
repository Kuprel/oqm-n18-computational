import N18.Radial.ChartLatitudeRise1208
import N18.Radial.ChartLatitudeRise1211
import N18.Radial.ChartLatitudeRise1212
import N18.Radial.ChartLatitudeRise1210
import N18.Radial.ChartLatitudeRise1214
import N18.Radial.ChartLatitudeRise1209

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem strip50 : Done 999950 1000000 100 1000 :=
  (across (across (across (across (across Rise1208.done Rise1211.done) Rise1212.done) Rise1210.done) Rise1214.done) Rise1209.done)

end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball
