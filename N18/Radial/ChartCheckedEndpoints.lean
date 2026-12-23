import N18.Radial.ChartDataOuterLast1C62500T46
import N18.Radial.ChartDataOuterLast1C62500T62
import N18.Radial.ChartDataOuterLast1C62500T78
import N18.Radial.ChartDataOuterLow0C62000T0
import N18.Radial.ChartDataOuterLow0C62000T13
import N18.Radial.ChartDataOuterLow0C62000T26
import N18.Radial.ChartCurvatureOuterMain
import N18.Radial.ChartCheckedCurvature

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast1C62500Prefix781 : ForTilts 11600 0 100000 62500 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 94) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLast1C62500Prefix780)
    BlockOuterLast1C62500T46.result)
    BlockOuterLast1C62500T62.result)
    BlockOuterLast1C62500T78.result

set_option maxRecDepth 8192 in
theorem outerLow0C62000Prefix781 : ForTilts 9020 45000 150000 62000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 39) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow0C62000T0.result)
    BlockOuterLow0C62000T13.result)
    BlockOuterLow0C62000T26.result

end N18.Radial.Fast
