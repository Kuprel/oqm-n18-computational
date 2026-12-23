import N18.Radial.ChartDataOuterLast0C62000T0
import N18.Radial.ChartDataOuterLast0C62000T14
import N18.Radial.ChartDataOuterLast0C62000T28
import N18.Radial.ChartDataOuterLast0C62000T42
import N18.Radial.ChartDataOuterLast0C68000T0
import N18.Radial.ChartDataOuterLast0C68000T14
import N18.Radial.ChartDataOuterLast1C65000T0
import N18.Radial.ChartDataOuterLast1C65000T19
import N18.Radial.ChartDataOuterLast1C65000T38
import N18.Radial.ChartDataOuterLast1C65000T57
import N18.Radial.ChartDataOuterLast2C60000T0
import N18.Radial.ChartDataOuterLast2C60000T15
import N18.Radial.ChartDataOuterLow0C62000T179
import N18.Radial.ChartDataOuterLow0C62000T194
import N18.Radial.ChartDataOuterLow0C62000T209
import N18.Radial.ChartDataOuterLow0C62000T224
import N18.Radial.ChartMomentCover
import N18.Radial.ChartMomentRadius
import N18.Radial.ChartCheckedGrids

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast0C62000 : ForTilts 9950 0 100000 62000 false Batch.outerEngine Series.outerLast_0
    (Series.outerLast_0.t₀ :: Series.outerLast_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast0C62000T0.result)
    BlockOuterLast0C62000T14.result)
    BlockOuterLast0C62000T28.result)
    BlockOuterLast0C62000T42.result

set_option maxRecDepth 8192 in
theorem outerLast0C68000Prefix821 : ForTilts 9950 0 100000 68000 false Batch.outerEngine Series.outerLast_0
    ((Series.outerLast_0.t₀ :: Series.outerLast_0.ts).take 28) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast0C68000T0.result)
    BlockOuterLast0C68000T14.result

set_option maxRecDepth 8192 in
theorem outerLast1C65000Prefix821 : ForTilts 11600 0 100000 65000 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 76) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast1C65000T0.result)
    BlockOuterLast1C65000T19.result)
    BlockOuterLast1C65000T38.result)
    BlockOuterLast1C65000T57.result

set_option maxRecDepth 8192 in
theorem outerLast2C60000 : ForTilts 11150 0 100000 60000 false Batch.outerEngine Series.outerLast_2
    (Series.outerLast_2.t₀ :: Series.outerLast_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast2C60000T0.result)
    BlockOuterLast2C60000T15.result

set_option maxRecDepth 8192 in
theorem outerLow0C62000 : ForTilts 9020 45000 150000 62000 true Batch.outerEngine Series.outerLow_0
    (Series.outerLow_0.t₀ :: Series.outerLow_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C62000Prefix810)
    BlockOuterLow0C62000T179.result)
    BlockOuterLow0C62000T194.result)
    BlockOuterLow0C62000T209.result)
    BlockOuterLow0C62000T224.result

end N18.Radial.Fast
