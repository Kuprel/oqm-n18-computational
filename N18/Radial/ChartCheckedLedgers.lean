import N18.Radial.ChartDataOuterLow0C64000T0
import N18.Radial.ChartDataOuterLow0C66000T0
import N18.Radial.ChartDataInnerLast0C0T0S6900
import N18.Radial.ChartDataInnerLow0C0T0S7720
import N18.Radial.ChartDataInnerMid0C0T0S9600
import N18.Radial.ChartFirstInner12C60000T18
import N18.Radial.ChartFirstOuter3C70000T0
import N18.Radial.ChartFirstScan
import N18.Radial.ChartMidTicket
import N18.Radial.ChartPeelRound
import N18.Radial.ChartTinyClaim
import N18.Radial.ChartCheckedBounds

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLow0C64000Prefix886 : ForTilts 9020 45000 150000 64000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 16) := by
  exact BlockOuterLow0C64000T0.result

set_option maxRecDepth 8192 in
theorem outerLow0C66000Prefix886 : ForTilts 9020 45000 150000 66000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 16) := by
  exact BlockOuterLow0C66000T0.result

end N18.Radial.Fast
