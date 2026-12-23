import N18.Radial.ChartDataOuterLast0C60000T0
import N18.Radial.ChartDataOuterLast0C60000T14
import N18.Radial.ChartDataOuterLast0C60000T28
import N18.Radial.ChartDataOuterLast0C60000T42
import N18.Radial.ChartDataOuterLast0C64000T0
import N18.Radial.ChartDataOuterLast0C64000T14
import N18.Radial.ChartDataOuterLast0C64000T28
import N18.Radial.ChartDataOuterLast0C64000T42
import N18.Radial.ChartDataOuterLast0C66000T0
import N18.Radial.ChartDataOuterLast0C66000T14
import N18.Radial.ChartDataOuterLast0C66000T28
import N18.Radial.ChartDataOuterLast0C66000T42
import N18.Radial.ChartDataOuterLast0C68000T28
import N18.Radial.ChartDataOuterLast0C68000T42
import N18.Radial.ChartDataOuterLast0C70000T0
import N18.Radial.ChartDataOuterLast0C70000T14
import N18.Radial.ChartDataOuterLast0C70000T28
import N18.Radial.ChartDataOuterLast0C70000T42
import N18.Radial.ChartDataOuterLast1C65000T76
import N18.Radial.ChartDataOuterLast1C65000T95
import N18.Radial.ChartDataOuterLast1C65000T114
import N18.Radial.ChartDataOuterLast1C65000T133
import N18.Radial.ChartDataOuterLast1C65000T152
import N18.Radial.ChartDataOuterLast1C65000T171
import N18.Radial.ChartDataOuterLast1C65000T190
import N18.Radial.ChartDataOuterLast1C65000T209
import N18.Radial.ChartDataOuterLast1C67500T0
import N18.Radial.ChartDataOuterLast1C67500T19
import N18.Radial.ChartDataOuterLast1C67500T38
import N18.Radial.ChartDataOuterLast1C67500T57
import N18.Radial.ChartDataOuterLast1C67500T76
import N18.Radial.ChartDataOuterLast1C67500T95
import N18.Radial.ChartDataOuterLast1C67500T114
import N18.Radial.ChartDataOuterLast1C67500T133
import N18.Radial.ChartDataOuterLast1C67500T152
import N18.Radial.ChartDataOuterLast1C67500T171
import N18.Radial.ChartDataOuterLast1C67500T190
import N18.Radial.ChartDataOuterLast1C67500T209
import N18.Radial.ChartDataOuterLast2C62000T0
import N18.Radial.ChartDataOuterLast2C62000T15
import N18.Radial.ChartDataOuterLast2C64000T0
import N18.Radial.ChartDataOuterLast2C64000T15
import N18.Radial.ChartDataOuterLast2C66000T0
import N18.Radial.ChartDataOuterLast2C66000T15
import N18.Radial.ChartDataOuterLast2C68000T0
import N18.Radial.ChartDataOuterLast2C68000T15
import N18.Radial.ChartDataOuterLast2C70000T0
import N18.Radial.ChartDataOuterLast2C70000T15
import N18.Radial.ChartAdaptiveResult
import N18.Radial.ChartClosedEnds
import N18.Radial.ChartFirstEagerCheck
import N18.Radial.ChartMidCertificate
import N18.Radial.ChartMidCornerPrices
import N18.Radial.ChartMidSampleGram
import N18.Radial.ChartNorthCheck
import N18.Radial.ChartPeelReduction
import N18.Radial.ChartTinyCollar
import N18.Radial.ChartTinyNodal
import N18.Radial.ChartCheckedMoments

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast0C60000 : ForTilts 9950 0 100000 60000 false Batch.outerEngine Series.outerLast_0
    (Series.outerLast_0.t₀ :: Series.outerLast_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast0C60000T0.result)
    BlockOuterLast0C60000T14.result)
    BlockOuterLast0C60000T28.result)
    BlockOuterLast0C60000T42.result

set_option maxRecDepth 8192 in
theorem outerLast0C64000 : ForTilts 9950 0 100000 64000 false Batch.outerEngine Series.outerLast_0
    (Series.outerLast_0.t₀ :: Series.outerLast_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast0C64000T0.result)
    BlockOuterLast0C64000T14.result)
    BlockOuterLast0C64000T28.result)
    BlockOuterLast0C64000T42.result

set_option maxRecDepth 8192 in
theorem outerLast0C66000 : ForTilts 9950 0 100000 66000 false Batch.outerEngine Series.outerLast_0
    (Series.outerLast_0.t₀ :: Series.outerLast_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast0C66000T0.result)
    BlockOuterLast0C66000T14.result)
    BlockOuterLast0C66000T28.result)
    BlockOuterLast0C66000T42.result

set_option maxRecDepth 8192 in
theorem outerLast0C68000 : ForTilts 9950 0 100000 68000 false Batch.outerEngine Series.outerLast_0
    (Series.outerLast_0.t₀ :: Series.outerLast_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLast0C68000Prefix821)
    BlockOuterLast0C68000T28.result)
    BlockOuterLast0C68000T42.result

set_option maxRecDepth 8192 in
theorem outerLast0C70000 : ForTilts 9950 0 100000 70000 false Batch.outerEngine Series.outerLast_0
    (Series.outerLast_0.t₀ :: Series.outerLast_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast0C70000T0.result)
    BlockOuterLast0C70000T14.result)
    BlockOuterLast0C70000T28.result)
    BlockOuterLast0C70000T42.result

set_option maxRecDepth 8192 in
theorem outerLast1C65000 : ForTilts 11600 0 100000 65000 false Batch.outerEngine Series.outerLast_1
    (Series.outerLast_1.t₀ :: Series.outerLast_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLast1C65000Prefix821)
    BlockOuterLast1C65000T76.result)
    BlockOuterLast1C65000T95.result)
    BlockOuterLast1C65000T114.result)
    BlockOuterLast1C65000T133.result)
    BlockOuterLast1C65000T152.result)
    BlockOuterLast1C65000T171.result)
    BlockOuterLast1C65000T190.result)
    BlockOuterLast1C65000T209.result

set_option maxRecDepth 8192 in
theorem outerLast1C67500 : ForTilts 11600 0 100000 67500 false Batch.outerEngine Series.outerLast_1
    (Series.outerLast_1.t₀ :: Series.outerLast_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast1C67500T0.result)
    BlockOuterLast1C67500T19.result)
    BlockOuterLast1C67500T38.result)
    BlockOuterLast1C67500T57.result)
    BlockOuterLast1C67500T76.result)
    BlockOuterLast1C67500T95.result)
    BlockOuterLast1C67500T114.result)
    BlockOuterLast1C67500T133.result)
    BlockOuterLast1C67500T152.result)
    BlockOuterLast1C67500T171.result)
    BlockOuterLast1C67500T190.result)
    BlockOuterLast1C67500T209.result

set_option maxRecDepth 8192 in
theorem outerLast2C62000 : ForTilts 11150 0 100000 62000 false Batch.outerEngine Series.outerLast_2
    (Series.outerLast_2.t₀ :: Series.outerLast_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast2C62000T0.result)
    BlockOuterLast2C62000T15.result

set_option maxRecDepth 8192 in
theorem outerLast2C64000 : ForTilts 11150 0 100000 64000 false Batch.outerEngine Series.outerLast_2
    (Series.outerLast_2.t₀ :: Series.outerLast_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast2C64000T0.result)
    BlockOuterLast2C64000T15.result

set_option maxRecDepth 8192 in
theorem outerLast2C66000 : ForTilts 11150 0 100000 66000 false Batch.outerEngine Series.outerLast_2
    (Series.outerLast_2.t₀ :: Series.outerLast_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast2C66000T0.result)
    BlockOuterLast2C66000T15.result

set_option maxRecDepth 8192 in
theorem outerLast2C68000 : ForTilts 11150 0 100000 68000 false Batch.outerEngine Series.outerLast_2
    (Series.outerLast_2.t₀ :: Series.outerLast_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast2C68000T0.result)
    BlockOuterLast2C68000T15.result

set_option maxRecDepth 8192 in
theorem outerLast2C70000 : ForTilts 11150 0 100000 70000 false Batch.outerEngine Series.outerLast_2
    (Series.outerLast_2.t₀ :: Series.outerLast_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast2C70000T0.result)
    BlockOuterLast2C70000T15.result

end N18.Radial.Fast
