import N18.Radial.ChartLatitudeRise1215
import N18.Radial.ChartLatitudeRise1217
import N18.Radial.ChartLatitudeRise1218
import N18.Radial.ChartLatitudeRise1221
import N18.Radial.ChartLatitudeDawnFirstStrip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem strip190 : Done 999810 1000000 100 1000 :=
  (above (across (across (across Rise1215.done Rise1217.done) Rise1218.done) Rise1221.done) strip50)

end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball
