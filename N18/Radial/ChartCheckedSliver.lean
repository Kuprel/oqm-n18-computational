import N18.Radial.ChartDataOuterLast1C70000T95
import N18.Radial.ChartDataOuterLast1C70000T114
import N18.Radial.ChartDataOuterLast1C70000T133
import N18.Radial.ChartDataOuterLast1C70000T152
import N18.Radial.ChartDataOuterLast1C70000T171
import N18.Radial.ChartDataOuterLast1C70000T190
import N18.Radial.ChartDataOuterLow0C64000T48
import N18.Radial.ChartDataOuterLow0C64000T64
import N18.Radial.ChartDataOuterLow0C66000T32
import N18.Radial.ChartDataOuterLow0C66000T48
import N18.Radial.ChartDataOuterLow0C68000T32
import N18.Radial.ChartDataOuterLow0C68000T48
import N18.Radial.ChartDataOuterLow0C70000T32
import N18.Radial.ChartDataOuterLow0C70000T48
import N18.Radial.ChartDataOuterLow1C60000T28
import N18.Radial.ChartDataOuterLow1C60000T42
import N18.Radial.ChartDataOuterLow1C60000T56
import N18.Radial.ChartDataOuterLow1C62000T0
import N18.Radial.ChartDataOuterLow1C62000T14
import N18.Radial.ChartDataOuterLow1C62000T28
import N18.Radial.ChartDataOuterLow1C62000T42
import N18.Radial.ChartDataOuterLow1C64000T0
import N18.Radial.ChartDataOuterLow1C64000T14
import N18.Radial.ChartDataOuterLow1C66000T0
import N18.Radial.ChartDataOuterLow2C65000T0
import N18.Radial.ChartDataOuterLow2C65000T10
import N18.Radial.ChartDataOuterLow2C65000T20
import N18.Radial.ChartDataOuterLow2C70000T0
import N18.Radial.ChartDataOuterLow2C70000T10
import N18.Radial.ChartDataOuterLow3C61250T0
import N18.Radial.ChartDataOuterLow3C61250T7
import N18.Radial.ChartDataOuterLow3C62500T0
import N18.Radial.ChartDataOuterLow3C62500T7
import N18.Radial.ChartDataOuterLow3C62500T14
import N18.Radial.ChartDataOuterLow3C65000T0
import N18.Radial.ChartDataOuterLow3C65000T7
import N18.Radial.ChartDataOuterLow3C68750T0
import N18.Radial.ChartDataOuterLow3C70000T14
import N18.Radial.ChartDataInnerLast3C0T0S16770
import N18.Radial.ChartDataInnerLast3C10000T0S16770
import N18.Radial.ChartDataInnerLast3C13333T0S16770
import N18.Radial.ChartDataInnerLast3C20000T0S22570
import N18.Radial.ChartDataInnerLast3C23333T0S22570
import N18.Radial.ChartDataInnerLast3C26666T0S22570
import N18.Radial.ChartDataInnerLast3C3333T0S16770
import N18.Radial.ChartDataInnerLast3C40000T0S22570
import N18.Radial.ChartDataInnerLast3C43333T0S22570
import N18.Radial.ChartDataInnerLast3C46666T0S22570
import N18.Radial.ChartDataInnerLast3C50000T0S22570
import N18.Radial.ChartDataInnerLast3C53333T0S22570
import N18.Radial.ChartDataInnerLast3C56666T0S22570
import N18.Radial.ChartDataInnerLast3C6666T0S16770
import N18.Radial.ChartFirstInner13C6000T52
import N18.Radial.ChartFirstInner3C37500T213
import N18.Radial.ChartFirstInner3C37500T214
import N18.Radial.ChartFirstNarrow
import N18.Radial.ChartFirstOuter0C60000T0
import N18.Radial.ChartFirstOuter0C60000T15
import N18.Radial.ChartFirstOuter0C60000T31
import N18.Radial.ChartFirstOuter0C60000T47
import N18.Radial.ChartFirstOuter0C60000T63
import N18.Radial.ChartFirstOuter0C66000T142
import N18.Radial.ChartMidModel
import N18.Radial.ChartPeelMap
import N18.Radial.ChartRimBranch
import N18.Radial.ChartRimFirstCells
import N18.Radial.ChartRimTip
import N18.Radial.ChartCheckedPolar

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast1C70000Prefix927 : ForTilts 11600 0 100000 70000 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 209) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLast1C70000Prefix906)
    BlockOuterLast1C70000T95.result)
    BlockOuterLast1C70000T114.result)
    BlockOuterLast1C70000T133.result)
    BlockOuterLast1C70000T152.result)
    BlockOuterLast1C70000T171.result)
    BlockOuterLast1C70000T190.result

set_option maxRecDepth 8192 in
theorem outerLow0C64000Prefix927 : ForTilts 9020 45000 150000 64000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 80) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C64000Prefix906)
    BlockOuterLow0C64000T48.result)
    BlockOuterLow0C64000T64.result

set_option maxRecDepth 8192 in
theorem outerLow0C66000Prefix927 : ForTilts 9020 45000 150000 66000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 64) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C66000Prefix906)
    BlockOuterLow0C66000T32.result)
    BlockOuterLow0C66000T48.result

set_option maxRecDepth 8192 in
theorem outerLow0C68000Prefix927 : ForTilts 9020 45000 150000 68000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 64) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C68000Prefix906)
    BlockOuterLow0C68000T32.result)
    BlockOuterLow0C68000T48.result

set_option maxRecDepth 8192 in
theorem outerLow0C70000Prefix927 : ForTilts 9020 45000 150000 70000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 64) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C70000Prefix906)
    BlockOuterLow0C70000T32.result)
    BlockOuterLow0C70000T48.result

set_option maxRecDepth 8192 in
theorem outerLow1C60000Prefix927 : ForTilts 8290 45000 150000 60000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 70) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C60000Prefix906)
    BlockOuterLow1C60000T28.result)
    BlockOuterLow1C60000T42.result)
    BlockOuterLow1C60000T56.result

set_option maxRecDepth 8192 in
theorem outerLow1C62000Prefix927 : ForTilts 8290 45000 150000 62000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 56) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow1C62000T0.result)
    BlockOuterLow1C62000T14.result)
    BlockOuterLow1C62000T28.result)
    BlockOuterLow1C62000T42.result

set_option maxRecDepth 8192 in
theorem outerLow1C64000Prefix927 : ForTilts 8290 45000 150000 64000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 28) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow1C64000T0.result)
    BlockOuterLow1C64000T14.result

set_option maxRecDepth 8192 in
theorem outerLow1C66000Prefix927 : ForTilts 8290 45000 150000 66000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 14) := by
  exact BlockOuterLow1C66000T0.result

set_option maxRecDepth 8192 in
theorem outerLow2C65000 : ForTilts 7010 45000 150000 65000 true Batch.outerEngine Series.outerLow_2
    (Series.outerLow_2.t₀ :: Series.outerLow_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow2C65000T0.result)
    BlockOuterLow2C65000T10.result)
    BlockOuterLow2C65000T20.result

set_option maxRecDepth 8192 in
theorem outerLow2C70000Prefix927 : ForTilts 7010 45000 150000 70000 true Batch.outerEngine Series.outerLow_2
    ((Series.outerLow_2.t₀ :: Series.outerLow_2.ts).take 20) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow2C70000T0.result)
    BlockOuterLow2C70000T10.result

set_option maxRecDepth 8192 in
theorem outerLow3C61250Prefix927 : ForTilts 5740 45000 150000 61250 true Batch.outerEngine Series.outerLow_3
    ((Series.outerLow_3.t₀ :: Series.outerLow_3.ts).take 14) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow3C61250T0.result)
    BlockOuterLow3C61250T7.result

set_option maxRecDepth 8192 in
theorem outerLow3C62500 : ForTilts 5740 45000 150000 62500 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow3C62500T0.result)
    BlockOuterLow3C62500T7.result)
    BlockOuterLow3C62500T14.result

set_option maxRecDepth 8192 in
theorem outerLow3C65000Prefix927 : ForTilts 5740 45000 150000 65000 true Batch.outerEngine Series.outerLow_3
    ((Series.outerLow_3.t₀ :: Series.outerLow_3.ts).take 14) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow3C65000T0.result)
    BlockOuterLow3C65000T7.result

set_option maxRecDepth 8192 in
theorem outerLow3C68750Prefix927 : ForTilts 5740 45000 150000 68750 true Batch.outerEngine Series.outerLow_3
    ((Series.outerLow_3.t₀ :: Series.outerLow_3.ts).take 7) := by
  exact BlockOuterLow3C68750T0.result

set_option maxRecDepth 8192 in
theorem outerLow3C70000 : ForTilts 5740 45000 150000 70000 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLow3C70000Prefix906)
    BlockOuterLow3C70000T14.result

end N18.Radial.Fast
