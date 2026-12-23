import N18.Radial.ChartDataOuterLow0C60000T131
import N18.Radial.ChartDataOuterLow0C60000T143
import N18.Radial.ChartDataOuterLow0C60000T155
import N18.Radial.ChartDataOuterLow0C60000T167
import N18.Radial.ChartDataOuterLow0C60000T179
import N18.Radial.ChartDataOuterLow0C60000T191
import N18.Radial.ChartDataOuterLow0C60000T203
import N18.Radial.ChartDataOuterLow0C60000T215
import N18.Radial.ChartDataOuterLow0C60000T227
import N18.Radial.ChartDataOuterLast1C62500T0
import N18.Radial.ChartDataOuterLast1C62500T15
import N18.Radial.ChartDataOuterLast1C62500T30
import N18.Radial.ChartCurvatureOuterPole

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLow0C60000 : ForTilts 9020 45000 150000 60000 true Batch.outerEngine Series.outerLow_0
    (Series.outerLow_0.t₀ :: Series.outerLow_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (upperPrefix765)
    BlockOuterLow0C60000T131.result)
    BlockOuterLow0C60000T143.result)
    BlockOuterLow0C60000T155.result)
    BlockOuterLow0C60000T167.result)
    BlockOuterLow0C60000T179.result)
    BlockOuterLow0C60000T191.result)
    BlockOuterLow0C60000T203.result)
    BlockOuterLow0C60000T215.result)
    BlockOuterLow0C60000T227.result

set_option maxRecDepth 8192 in
theorem outerLast1C62500Prefix780 : ForTilts 11600 0 100000 62500 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 46) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast1C62500T0.result)
    BlockOuterLast1C62500T15.result)
    BlockOuterLast1C62500T30.result

end N18.Radial.Fast
