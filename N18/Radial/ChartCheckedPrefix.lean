import N18.Radial.ChartDataOuterLast1C60000T1
import N18.Radial.ChartDataOuterLast1C60000T5
import N18.Radial.ChartDataOuterLow0C60000T13
import N18.Radial.ChartDataOuterLow0C60000T5
import N18.Radial.ChartDataOuterLow0C60000T1
import N18.Radial.ChartDataOuterLow0C60000T9
import N18.Radial.ChartDataOuterLast1C60000T9
import N18.Radial.ChartDataOuterLast1C60000T14
import N18.Radial.ChartInitialPrices
import N18.Radial.ChartFastGroup

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem lowerPrefix710 : ForTilts 11600 0 100000 60000 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 19) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast1C60000T0.result)
    BlockOuterLast1C60000T1.result)
    BlockOuterLast1C60000T5.result)
    BlockOuterLast1C60000T9.result)
    BlockOuterLast1C60000T14.result

set_option maxRecDepth 8192 in
theorem upperPrefix710 : ForTilts 9020 45000 150000 60000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 16) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (Work693.result)
    BlockOuterLow0C60000T1.result)
    BlockOuterLow0C60000T5.result)
    BlockOuterLow0C60000T9.result)
    BlockOuterLow0C60000T13.result

end N18.Radial.Fast
