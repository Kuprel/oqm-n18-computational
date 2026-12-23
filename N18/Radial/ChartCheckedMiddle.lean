import N18.Radial.ChartDataOuterLast1C70000T209
import N18.Radial.ChartDataOuterLow0C64000T80
import N18.Radial.ChartDataOuterLow0C64000T96
import N18.Radial.ChartDataOuterLow0C64000T112
import N18.Radial.ChartDataOuterLow0C64000T128
import N18.Radial.ChartDataOuterLow0C64000T144
import N18.Radial.ChartDataOuterLow0C66000T64
import N18.Radial.ChartDataOuterLow0C66000T80
import N18.Radial.ChartDataOuterLow0C66000T96
import N18.Radial.ChartDataOuterLow0C66000T112
import N18.Radial.ChartDataOuterLow0C68000T64
import N18.Radial.ChartDataOuterLow0C68000T80
import N18.Radial.ChartDataOuterLow0C70000T64
import N18.Radial.ChartDataOuterLow0C70000T80
import N18.Radial.ChartDataOuterLow1C60000T70
import N18.Radial.ChartDataOuterLow1C60000T84
import N18.Radial.ChartDataOuterLow1C60000T98
import N18.Radial.ChartDataOuterLow1C62000T56
import N18.Radial.ChartDataOuterLow1C62000T70
import N18.Radial.ChartDataOuterLow1C62000T84
import N18.Radial.ChartDataOuterLow1C62000T98
import N18.Radial.ChartDataOuterLow1C64000T28
import N18.Radial.ChartDataOuterLow1C64000T42
import N18.Radial.ChartDataOuterLow1C64000T56
import N18.Radial.ChartDataOuterLow1C64000T70
import N18.Radial.ChartDataOuterLow1C66000T14
import N18.Radial.ChartDataOuterLow1C66000T28
import N18.Radial.ChartDataOuterLow1C66000T42
import N18.Radial.ChartDataOuterLow1C68000T0
import N18.Radial.ChartDataOuterLow1C70000T0
import N18.Radial.ChartDataOuterLow1C70000T14
import N18.Radial.ChartDataOuterLow2C63333T0
import N18.Radial.ChartDataOuterLow2C66666T0
import N18.Radial.ChartDataOuterLow2C66666T10
import N18.Radial.ChartDataOuterLow2C66666T20
import N18.Radial.ChartDataOuterLow2C68333T0
import N18.Radial.ChartDataOuterLow2C70000T20
import N18.Radial.ChartDataOuterLow3C60000T0
import N18.Radial.ChartDataOuterLow3C60000T7
import N18.Radial.ChartDataOuterLow3C60000T14
import N18.Radial.ChartDataOuterLow3C63750T0
import N18.Radial.ChartDataOuterLow3C65000T14
import N18.Radial.ChartDataOuterLow3C67500T0
import N18.Radial.ChartDataOuterLow3C67500T7
import N18.Radial.ChartDataOuterLow3C67500T14
import N18.Radial.ChartFirstOuter0C62000T175
import N18.Radial.ChartFirstOuter0C60000T127
import N18.Radial.ChartFirstOuter0C60000T159
import N18.Radial.ChartDataInnerLast1C5000T0S12670
import N18.Radial.ChartDataInnerLast0C1666T11S10350
import N18.Radial.ChartFirstOuter2C60000T0
import N18.Radial.ChartFirstOuter0C62000T63
import N18.Radial.ChartFirstOuter0C60000T175
import N18.Radial.ChartFirstPricedRun
import N18.Radial.ChartFirstOuter0C64000T63
import N18.Radial.ChartFirstOuter0C62000T95
import N18.Radial.ChartFirstOuter0C60000T143
import N18.Radial.ChartFirstOuter0C60000T207
import N18.Radial.ChartMidOuterFactors
import N18.Radial.ChartFirstOuter0C62000T0
import N18.Radial.ChartDataInnerLast0C1666T0S10350
import N18.Radial.ChartRimRound
import N18.Radial.ChartDataInnerLast0C3333T0S10350
import N18.Radial.ChartFirstOuter0C62000T31
import N18.Radial.ChartTinyNativeQuick
import N18.Radial.ChartFirstOuter0C60000T95
import N18.Radial.ChartFirstOuter0C60000T191
import N18.Radial.ChartFirstOuter0C62000T143
import N18.Radial.ChartRimNativeRound
import N18.Radial.ChartFirstOuter0C62000T207
import N18.Radial.ChartDataInnerLast0C0T0S10350
import N18.Radial.ChartFirstOuter0C62000T111
import N18.Radial.ChartFirstOuter0C64000T31
import N18.Radial.ChartFirstOuter0C62000T191
import N18.Radial.ChartFirstOuter0C64000T15
import N18.Radial.ChartDataInnerLast0C5000T0S10350
import N18.Radial.ChartFirstOuter0C60000T79
import N18.Radial.ChartMidFirstRun
import N18.Radial.ChartDataInnerLast1C12500T0S12670
import N18.Radial.ChartFirstOuter0C62000T159
import N18.Radial.ChartFirstOuter0C60000T111
import N18.Radial.ChartFirstOuter3C70000T1
import N18.Radial.ChartFirstOuter0C62000T15
import N18.Radial.ChartFirstOuter0C64000T0
import N18.Radial.ChartDataInnerLast1C10000T0S12670
import N18.Radial.ChartFirstOuter0C62000T47
import N18.Radial.ChartFirstOuter0C62000T127
import N18.Radial.ChartDataInnerLast0C0T11S10350
import N18.Radial.ChartFirstOuter0C62000T79
import N18.Radial.ChartDataInnerLast1C7500T0S12670
import N18.Radial.ChartCheckedSliver

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast1C70000 : ForTilts 11600 0 100000 70000 false Batch.outerEngine Series.outerLast_1
    (Series.outerLast_1.t₀ :: Series.outerLast_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLast1C70000Prefix927)
    BlockOuterLast1C70000T209.result

set_option maxRecDepth 8192 in
theorem outerLow0C64000Prefix969 : ForTilts 9020 45000 150000 64000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 160) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C64000Prefix927)
    BlockOuterLow0C64000T80.result)
    BlockOuterLow0C64000T96.result)
    BlockOuterLow0C64000T112.result)
    BlockOuterLow0C64000T128.result)
    BlockOuterLow0C64000T144.result

set_option maxRecDepth 8192 in
theorem outerLow0C66000Prefix969 : ForTilts 9020 45000 150000 66000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 128) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C66000Prefix927)
    BlockOuterLow0C66000T64.result)
    BlockOuterLow0C66000T80.result)
    BlockOuterLow0C66000T96.result)
    BlockOuterLow0C66000T112.result

set_option maxRecDepth 8192 in
theorem outerLow0C68000Prefix969 : ForTilts 9020 45000 150000 68000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 96) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C68000Prefix927)
    BlockOuterLow0C68000T64.result)
    BlockOuterLow0C68000T80.result

set_option maxRecDepth 8192 in
theorem outerLow0C70000Prefix969 : ForTilts 9020 45000 150000 70000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 96) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C70000Prefix927)
    BlockOuterLow0C70000T64.result)
    BlockOuterLow0C70000T80.result

set_option maxRecDepth 8192 in
theorem outerLow1C60000 : ForTilts 8290 45000 150000 60000 true Batch.outerEngine Series.outerLow_1
    (Series.outerLow_1.t₀ :: Series.outerLow_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C60000Prefix927)
    BlockOuterLow1C60000T70.result)
    BlockOuterLow1C60000T84.result)
    BlockOuterLow1C60000T98.result

set_option maxRecDepth 8192 in
theorem outerLow1C62000 : ForTilts 8290 45000 150000 62000 true Batch.outerEngine Series.outerLow_1
    (Series.outerLow_1.t₀ :: Series.outerLow_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C62000Prefix927)
    BlockOuterLow1C62000T56.result)
    BlockOuterLow1C62000T70.result)
    BlockOuterLow1C62000T84.result)
    BlockOuterLow1C62000T98.result

set_option maxRecDepth 8192 in
theorem outerLow1C64000Prefix969 : ForTilts 8290 45000 150000 64000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 84) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C64000Prefix927)
    BlockOuterLow1C64000T28.result)
    BlockOuterLow1C64000T42.result)
    BlockOuterLow1C64000T56.result)
    BlockOuterLow1C64000T70.result

set_option maxRecDepth 8192 in
theorem outerLow1C66000Prefix969 : ForTilts 8290 45000 150000 66000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 56) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C66000Prefix927)
    BlockOuterLow1C66000T14.result)
    BlockOuterLow1C66000T28.result)
    BlockOuterLow1C66000T42.result

set_option maxRecDepth 8192 in
theorem outerLow1C68000Prefix969 : ForTilts 8290 45000 150000 68000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 14) := by
  exact BlockOuterLow1C68000T0.result

set_option maxRecDepth 8192 in
theorem outerLow1C70000Prefix969 : ForTilts 8290 45000 150000 70000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 28) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow1C70000T0.result)
    BlockOuterLow1C70000T14.result

set_option maxRecDepth 8192 in
theorem outerLow2C63333Prefix969 : ForTilts 7010 45000 150000 63333 true Batch.outerEngine Series.outerLow_2
    ((Series.outerLow_2.t₀ :: Series.outerLow_2.ts).take 10) := by
  exact BlockOuterLow2C63333T0.result

set_option maxRecDepth 8192 in
theorem outerLow2C66666 : ForTilts 7010 45000 150000 66666 true Batch.outerEngine Series.outerLow_2
    (Series.outerLow_2.t₀ :: Series.outerLow_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow2C66666T0.result)
    BlockOuterLow2C66666T10.result)
    BlockOuterLow2C66666T20.result

set_option maxRecDepth 8192 in
theorem outerLow2C68333Prefix969 : ForTilts 7010 45000 150000 68333 true Batch.outerEngine Series.outerLow_2
    ((Series.outerLow_2.t₀ :: Series.outerLow_2.ts).take 10) := by
  exact BlockOuterLow2C68333T0.result

set_option maxRecDepth 8192 in
theorem outerLow2C70000 : ForTilts 7010 45000 150000 70000 true Batch.outerEngine Series.outerLow_2
    (Series.outerLow_2.t₀ :: Series.outerLow_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLow2C70000Prefix927)
    BlockOuterLow2C70000T20.result

set_option maxRecDepth 8192 in
theorem outerLow3C60000 : ForTilts 5740 45000 150000 60000 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow3C60000T0.result)
    BlockOuterLow3C60000T7.result)
    BlockOuterLow3C60000T14.result

set_option maxRecDepth 8192 in
theorem outerLow3C63750Prefix969 : ForTilts 5740 45000 150000 63750 true Batch.outerEngine Series.outerLow_3
    ((Series.outerLow_3.t₀ :: Series.outerLow_3.ts).take 7) := by
  exact BlockOuterLow3C63750T0.result

set_option maxRecDepth 8192 in
theorem outerLow3C65000 : ForTilts 5740 45000 150000 65000 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLow3C65000Prefix927)
    BlockOuterLow3C65000T14.result

set_option maxRecDepth 8192 in
theorem outerLow3C67500 : ForTilts 5740 45000 150000 67500 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow3C67500T0.result)
    BlockOuterLow3C67500T7.result)
    BlockOuterLow3C67500T14.result

end N18.Radial.Fast
