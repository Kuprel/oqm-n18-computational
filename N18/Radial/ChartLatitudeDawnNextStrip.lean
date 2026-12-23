import N18.Radial.ChartLatitudeRise1311
import N18.Radial.ChartLatitudeRise1328
import N18.Radial.ChartLatitudeRise1313
import N18.Radial.ChartLatitudeRise1329
import N18.Radial.ChartLatitudeRise1305
import N18.Radial.ChartLatitudeDawnTinyStrip

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem tiny300 : Done 999700 1000000 2 100 :=
  (above (across (across (across (across Rise1311.done Rise1328.done) Rise1313.done) Rise1329.done) Rise1305.done) tiny50)

end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball
