import N18.Radial.ChartDataOuterLast1C60000T19
import N18.Radial.ChartDataOuterLast1C60000T24
import N18.Radial.ChartDataOuterLast1C60000T29
import N18.Radial.ChartDataOuterLow0C60000T16
import N18.Radial.ChartDataOuterLow0C60000T20
import N18.Radial.ChartDataOuterLow0C60000T24
import N18.Radial.ChartDataOuterLast1C60000T34
import N18.Radial.ChartDataOuterLow0C60000T28
import N18.Radial.ChartDataOuterLow0C60000T36
import N18.Radial.ChartDataOuterLow0C60000T32
import N18.Radial.ChartDataOuterLast1C60000T47
import N18.Radial.ChartDataOuterLast1C60000T40
import N18.Radial.ChartFastRowGroup

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem lowerPrefix729 : ForTilts 11600 0 100000 60000 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 54) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (lowerPrefix710)
    BlockOuterLast1C60000T19.result)
    BlockOuterLast1C60000T24.result)
    BlockOuterLast1C60000T29.result)
    BlockOuterLast1C60000T34.result)
    BlockOuterLast1C60000T40.result)
    BlockOuterLast1C60000T47.result

set_option maxRecDepth 8192 in
theorem upperPrefix729 : ForTilts 9020 45000 150000 60000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 40) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (upperPrefix710)
    BlockOuterLow0C60000T16.result)
    BlockOuterLow0C60000T20.result)
    BlockOuterLow0C60000T24.result)
    BlockOuterLow0C60000T28.result)
    BlockOuterLow0C60000T32.result)
    BlockOuterLow0C60000T36.result

end N18.Radial.Fast
