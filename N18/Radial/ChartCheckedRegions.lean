import N18.Radial.ChartDataOuterLast1C62500T94
import N18.Radial.ChartDataOuterLast1C62500T110
import N18.Radial.ChartDataOuterLast1C62500T126
import N18.Radial.ChartDataOuterLast1C62500T142
import N18.Radial.ChartDataOuterLow0C62000T39
import N18.Radial.ChartDataOuterLow0C62000T52
import N18.Radial.ChartDataOuterLow0C62000T65
import N18.Radial.ChartDataOuterLow0C62000T78
import N18.Radial.ChartDataOuterLow0C62000T91
import N18.Radial.ChartCurvatureInnerPole
import N18.Radial.ChartCurvatureOuterGrid
import N18.Radial.ChartCurvatureRegion
import N18.Radial.ChartCheckedEndpoints

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast1C62500Prefix792 : ForTilts 11600 0 100000 62500 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 158) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLast1C62500Prefix781)
    BlockOuterLast1C62500T94.result)
    BlockOuterLast1C62500T110.result)
    BlockOuterLast1C62500T126.result)
    BlockOuterLast1C62500T142.result

set_option maxRecDepth 8192 in
theorem outerLow0C62000Prefix792 : ForTilts 9020 45000 150000 62000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 104) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C62000Prefix781)
    BlockOuterLow0C62000T39.result)
    BlockOuterLow0C62000T52.result)
    BlockOuterLow0C62000T65.result)
    BlockOuterLow0C62000T78.result)
    BlockOuterLow0C62000T91.result

end N18.Radial.Fast
