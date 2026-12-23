import N18.Radial.ChartDataOuterLow0C64000T160
import N18.Radial.ChartDataOuterLow0C64000T176
import N18.Radial.ChartDataOuterLow0C64000T192
import N18.Radial.ChartDataOuterLow0C64000T208
import N18.Radial.ChartDataOuterLow0C64000T224
import N18.Radial.ChartDataOuterLow0C66000T128
import N18.Radial.ChartDataOuterLow0C66000T144
import N18.Radial.ChartDataOuterLow0C66000T160
import N18.Radial.ChartDataOuterLow0C66000T176
import N18.Radial.ChartDataOuterLow0C66000T192
import N18.Radial.ChartDataOuterLow0C66000T208
import N18.Radial.ChartDataOuterLow0C66000T224
import N18.Radial.ChartDataOuterLow0C68000T96
import N18.Radial.ChartDataOuterLow0C68000T112
import N18.Radial.ChartDataOuterLow0C68000T128
import N18.Radial.ChartDataOuterLow0C68000T144
import N18.Radial.ChartDataOuterLow0C68000T160
import N18.Radial.ChartDataOuterLow0C68000T176
import N18.Radial.ChartDataOuterLow0C68000T192
import N18.Radial.ChartDataOuterLow0C68000T208
import N18.Radial.ChartDataOuterLow0C70000T96
import N18.Radial.ChartDataOuterLow0C70000T112
import N18.Radial.ChartDataOuterLow0C70000T128
import N18.Radial.ChartDataOuterLow0C70000T144
import N18.Radial.ChartDataOuterLow0C70000T160
import N18.Radial.ChartDataOuterLow0C70000T176
import N18.Radial.ChartDataOuterLow1C64000T84
import N18.Radial.ChartDataOuterLow1C64000T98
import N18.Radial.ChartDataOuterLow1C66000T56
import N18.Radial.ChartDataOuterLow1C66000T70
import N18.Radial.ChartDataOuterLow1C68000T14
import N18.Radial.ChartDataOuterLow1C68000T28
import N18.Radial.ChartDataOuterLow1C68000T42
import N18.Radial.ChartDataOuterLow1C68000T56
import N18.Radial.ChartDataOuterLow1C70000T28
import N18.Radial.ChartDataOuterLow1C70000T42
import N18.Radial.ChartDataOuterLow1C70000T56
import N18.Radial.ChartDataOuterLow1C70000T70
import N18.Radial.ChartDataOuterLow2C61666T0
import N18.Radial.ChartDataOuterLow2C61666T10
import N18.Radial.ChartDataOuterLow2C68333T10
import N18.Radial.ChartDataOuterLow2C68333T20
import N18.Radial.ChartDataOuterLow3C63750T7
import N18.Radial.ChartDataOuterLow3C63750T14
import N18.Radial.ChartFirstOuter0C66000
import N18.Radial.ChartFirstOuter0C70000T15
import N18.Radial.ChartMidCheckOL60000T18323
import N18.Radial.ChartMidCheckOL60000T0
import N18.Radial.ChartFirstOuter0C70000T95
import N18.Radial.ChartFirstOuter0C70000T63
import N18.Radial.ChartFirstOuter0C70000T79
import N18.Radial.ChartDataInnerLast0C5000T11S10350
import N18.Radial.ChartFirstOuter0C70000T31
import N18.Radial.ChartDataInnerLast1C7500T66S12670
import N18.Radial.ChartFirstOuter0C62000
import N18.Radial.ChartFirstOuter0C64000
import N18.Radial.ChartMidDirectPair
import N18.Radial.ChartFirstOuter0C60000
import N18.Radial.ChartMidCheckOL70000T18323
import N18.Radial.ChartFirstOuter0C68000
import N18.Radial.ChartFirstBandsRun
import N18.Radial.ChartMidCheckOL60000T36639
import N18.Radial.ChartDataInnerLast0C3333T11S10350
import N18.Radial.ChartFirstOuter0C70000T0
import N18.Radial.ChartDataInnerLast1C5000T66S12670
import N18.Radial.ChartRimCoastCells
import N18.Radial.ChartDataInnerLast1C12500T11S12670
import N18.Radial.ChartCheckedMiddle

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLow0C64000 : ForTilts 9020 45000 150000 64000 true Batch.outerEngine Series.outerLow_0
    (Series.outerLow_0.t₀ :: Series.outerLow_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C64000Prefix969)
    BlockOuterLow0C64000T160.result)
    BlockOuterLow0C64000T176.result)
    BlockOuterLow0C64000T192.result)
    BlockOuterLow0C64000T208.result)
    BlockOuterLow0C64000T224.result

set_option maxRecDepth 8192 in
theorem outerLow0C66000 : ForTilts 9020 45000 150000 66000 true Batch.outerEngine Series.outerLow_0
    (Series.outerLow_0.t₀ :: Series.outerLow_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C66000Prefix969)
    BlockOuterLow0C66000T128.result)
    BlockOuterLow0C66000T144.result)
    BlockOuterLow0C66000T160.result)
    BlockOuterLow0C66000T176.result)
    BlockOuterLow0C66000T192.result)
    BlockOuterLow0C66000T208.result)
    BlockOuterLow0C66000T224.result

set_option maxRecDepth 8192 in
theorem outerLow0C68000Prefix988 : ForTilts 9020 45000 150000 68000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 224) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C68000Prefix969)
    BlockOuterLow0C68000T96.result)
    BlockOuterLow0C68000T112.result)
    BlockOuterLow0C68000T128.result)
    BlockOuterLow0C68000T144.result)
    BlockOuterLow0C68000T160.result)
    BlockOuterLow0C68000T176.result)
    BlockOuterLow0C68000T192.result)
    BlockOuterLow0C68000T208.result

set_option maxRecDepth 8192 in
theorem outerLow0C70000Prefix988 : ForTilts 9020 45000 150000 70000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 192) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C70000Prefix969)
    BlockOuterLow0C70000T96.result)
    BlockOuterLow0C70000T112.result)
    BlockOuterLow0C70000T128.result)
    BlockOuterLow0C70000T144.result)
    BlockOuterLow0C70000T160.result)
    BlockOuterLow0C70000T176.result

set_option maxRecDepth 8192 in
theorem outerLow1C64000 : ForTilts 8290 45000 150000 64000 true Batch.outerEngine Series.outerLow_1
    (Series.outerLow_1.t₀ :: Series.outerLow_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C64000Prefix969)
    BlockOuterLow1C64000T84.result)
    BlockOuterLow1C64000T98.result

set_option maxRecDepth 8192 in
theorem outerLow1C66000Prefix988 : ForTilts 8290 45000 150000 66000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 84) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C66000Prefix969)
    BlockOuterLow1C66000T56.result)
    BlockOuterLow1C66000T70.result

set_option maxRecDepth 8192 in
theorem outerLow1C68000Prefix988 : ForTilts 8290 45000 150000 68000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 70) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C68000Prefix969)
    BlockOuterLow1C68000T14.result)
    BlockOuterLow1C68000T28.result)
    BlockOuterLow1C68000T42.result)
    BlockOuterLow1C68000T56.result

set_option maxRecDepth 8192 in
theorem outerLow1C70000Prefix988 : ForTilts 8290 45000 150000 70000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 84) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C70000Prefix969)
    BlockOuterLow1C70000T28.result)
    BlockOuterLow1C70000T42.result)
    BlockOuterLow1C70000T56.result)
    BlockOuterLow1C70000T70.result

set_option maxRecDepth 8192 in
theorem outerLow2C61666Prefix988 : ForTilts 7010 45000 150000 61666 true Batch.outerEngine Series.outerLow_2
    ((Series.outerLow_2.t₀ :: Series.outerLow_2.ts).take 20) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow2C61666T0.result)
    BlockOuterLow2C61666T10.result

set_option maxRecDepth 8192 in
theorem outerLow2C68333 : ForTilts 7010 45000 150000 68333 true Batch.outerEngine Series.outerLow_2
    (Series.outerLow_2.t₀ :: Series.outerLow_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow2C68333Prefix969)
    BlockOuterLow2C68333T10.result)
    BlockOuterLow2C68333T20.result

set_option maxRecDepth 8192 in
theorem outerLow3C63750 : ForTilts 5740 45000 150000 63750 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow3C63750Prefix969)
    BlockOuterLow3C63750T7.result)
    BlockOuterLow3C63750T14.result

end N18.Radial.Fast
