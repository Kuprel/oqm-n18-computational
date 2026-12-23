import N18.Radial.ChartDataOuterLast1C62500T158
import N18.Radial.ChartDataOuterLast1C62500T175
import N18.Radial.ChartDataOuterLast1C62500T192
import N18.Radial.ChartDataOuterLast1C62500T209
import N18.Radial.ChartDataOuterLow0C62000T104
import N18.Radial.ChartDataOuterLow0C62000T119
import N18.Radial.ChartDataOuterLow0C62000T134
import N18.Radial.ChartDataOuterLow0C62000T149
import N18.Radial.ChartDataOuterLow0C62000T164
import N18.Radial.ChartByNodes
import N18.Radial.ChartDirectNode
import N18.Radial.ChartCheckedRegions

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast1C62500 : ForTilts 11600 0 100000 62500 false Batch.outerEngine Series.outerLast_1
    (Series.outerLast_1.t₀ :: Series.outerLast_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLast1C62500Prefix792)
    BlockOuterLast1C62500T158.result)
    BlockOuterLast1C62500T175.result)
    BlockOuterLast1C62500T192.result)
    BlockOuterLast1C62500T209.result

set_option maxRecDepth 8192 in
theorem outerLow0C62000Prefix810 : ForTilts 9020 45000 150000 62000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 179) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C62000Prefix792)
    BlockOuterLow0C62000T104.result)
    BlockOuterLow0C62000T119.result)
    BlockOuterLow0C62000T134.result)
    BlockOuterLow0C62000T149.result)
    BlockOuterLow0C62000T164.result

end N18.Radial.Fast
