import N18.Radial.ChartDataOuterLow0C60000T44
import N18.Radial.ChartDataOuterLow0C60000T40
import N18.Radial.ChartDataOuterLast1C60000T54
import N18.Radial.ChartDataOuterLast1C60000T63
import N18.Radial.ChartDataOuterLow0C60000T53
import N18.Radial.ChartDataOuterLow0C60000T48
import N18.Radial.ChartDataOuterLast1C60000T72
import N18.Radial.ChartDataOuterLast1C60000T81
import N18.Radial.ChartDataOuterLast1C60000T90
import N18.Radial.ChartDataOuterLast1C60000T100
import N18.Radial.ChartDataOuterLow0C60000T58
import N18.Radial.ChartDataOuterLow0C60000T66
import N18.Radial.ChartDataOuterLast1C60000T110
import N18.Radial.ChartDataOuterLow0C60000T74
import N18.Radial.ChartCurvatureEnvelope

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem lowerPrefix742 : ForTilts 11600 0 100000 60000 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 121) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (lowerPrefix729)
    BlockOuterLast1C60000T54.result)
    BlockOuterLast1C60000T63.result)
    BlockOuterLast1C60000T72.result)
    BlockOuterLast1C60000T81.result)
    BlockOuterLast1C60000T90.result)
    BlockOuterLast1C60000T100.result)
    BlockOuterLast1C60000T110.result

set_option maxRecDepth 8192 in
theorem upperPrefix742 : ForTilts 9020 45000 150000 60000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 83) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (upperPrefix729)
    BlockOuterLow0C60000T40.result)
    BlockOuterLow0C60000T44.result)
    BlockOuterLow0C60000T48.result)
    BlockOuterLow0C60000T53.result)
    BlockOuterLow0C60000T58.result)
    BlockOuterLow0C60000T66.result)
    BlockOuterLow0C60000T74.result

end N18.Radial.Fast
