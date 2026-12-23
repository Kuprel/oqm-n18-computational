import N18.Radial.ChartDataOuterLast1C60000T121
import N18.Radial.ChartDataOuterLast1C60000T134
import N18.Radial.ChartDataOuterLast1C60000T146
import N18.Radial.ChartDataOuterLow0C60000T83
import N18.Radial.ChartDataOuterLow0C60000T95
import N18.Radial.ChartDataOuterLast1C60000T159
import N18.Radial.ChartDataOuterLast1C60000T173
import N18.Radial.ChartDataOuterLow0C60000T107
import N18.Radial.ChartDataOuterLast1C60000T187
import N18.Radial.ChartDataOuterLast1C60000T201
import N18.Radial.ChartDataOuterLow0C60000T119
import N18.Radial.ChartDataOuterLast1C60000T214
import N18.Radial.ChartCurvatureSegments

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem lowerPrefix765 : ForTilts 11600 0 100000 60000 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 226) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (lowerPrefix742)
    BlockOuterLast1C60000T121.result)
    BlockOuterLast1C60000T134.result)
    BlockOuterLast1C60000T146.result)
    BlockOuterLast1C60000T159.result)
    BlockOuterLast1C60000T173.result)
    BlockOuterLast1C60000T187.result)
    BlockOuterLast1C60000T201.result)
    BlockOuterLast1C60000T214.result

set_option maxRecDepth 8192 in
theorem upperPrefix765 : ForTilts 9020 45000 150000 60000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 131) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (upperPrefix742)
    BlockOuterLow0C60000T83.result)
    BlockOuterLow0C60000T95.result)
    BlockOuterLow0C60000T107.result)
    BlockOuterLow0C60000T119.result

theorem outerLast1C60000 : ForTilts 11600 0 100000 60000 false Batch.outerEngine Series.outerLast_1
    (Series.outerLast_1.t₀ :: Series.outerLast_1.ts) := by
  exact lowerPrefix765

end N18.Radial.Fast
