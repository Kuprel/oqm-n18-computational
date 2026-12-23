import N18.Radial.ChartDataOuterLast1C70000T0
import N18.Radial.ChartDataOuterLast1C70000T19
import N18.Radial.ChartDataOuterLast1C70000T38
import N18.Radial.ChartDataOuterLast1C70000T57
import N18.Radial.ChartDataOuterLast1C70000T76
import N18.Radial.ChartDataOuterLow0C64000T16
import N18.Radial.ChartDataOuterLow0C64000T32
import N18.Radial.ChartDataOuterLow0C66000T16
import N18.Radial.ChartDataOuterLow0C68000T0
import N18.Radial.ChartDataOuterLow0C68000T16
import N18.Radial.ChartDataOuterLow0C70000T0
import N18.Radial.ChartDataOuterLow0C70000T16
import N18.Radial.ChartDataOuterLow1C60000T0
import N18.Radial.ChartDataOuterLow1C60000T14
import N18.Radial.ChartDataOuterLow3C70000T0
import N18.Radial.ChartDataOuterLow3C70000T7
import N18.Radial.ChartDataInnerLast0C0T1S6900
import N18.Radial.ChartDataInnerLast3C13333T0S22570
import N18.Radial.ChartDataInnerLast3C16666T0S22570
import N18.Radial.ChartDataInnerLast3C30000T0S22570
import N18.Radial.ChartDataInnerLast3C33333T0S22570
import N18.Radial.ChartDataInnerLast3C36666T0S22570
import N18.Radial.ChartDataInnerLast3C60000T0S22570
import N18.Radial.ChartDataInnerLast3C60000T4S22570
import N18.Radial.ChartDataInnerLow0C0T1S7720
import N18.Radial.ChartDataInnerMid0C0T1S9600
import N18.Radial.ChartFirstInner0C3600T290
import N18.Radial.ChartFirstQuickCheck
import N18.Radial.ChartMidBatch
import N18.Radial.ChartMidFirstPrice
import N18.Radial.ChartMidShortGramProof
import N18.Radial.ChartPeelPiece
import N18.Radial.ChartTinyPolarPaid
import N18.Radial.ChartTinyReady
import N18.Radial.ChartCheckedLedgers

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLast1C70000Prefix906 : ForTilts 11600 0 100000 70000 false Batch.outerEngine Series.outerLast_1
    ((Series.outerLast_1.t₀ :: Series.outerLast_1.ts).take 95) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLast1C70000T0.result)
    BlockOuterLast1C70000T19.result)
    BlockOuterLast1C70000T38.result)
    BlockOuterLast1C70000T57.result)
    BlockOuterLast1C70000T76.result

set_option maxRecDepth 8192 in
theorem outerLow0C64000Prefix906 : ForTilts 9020 45000 150000 64000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 48) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C64000Prefix886)
    BlockOuterLow0C64000T16.result)
    BlockOuterLow0C64000T32.result

set_option maxRecDepth 8192 in
theorem outerLow0C66000Prefix906 : ForTilts 9020 45000 150000 66000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 32) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLow0C66000Prefix886)
    BlockOuterLow0C66000T16.result

set_option maxRecDepth 8192 in
theorem outerLow0C68000Prefix906 : ForTilts 9020 45000 150000 68000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 32) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow0C68000T0.result)
    BlockOuterLow0C68000T16.result

set_option maxRecDepth 8192 in
theorem outerLow0C70000Prefix906 : ForTilts 9020 45000 150000 70000 true Batch.outerEngine Series.outerLow_0
    ((Series.outerLow_0.t₀ :: Series.outerLow_0.ts).take 32) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow0C70000T0.result)
    BlockOuterLow0C70000T16.result

set_option maxRecDepth 8192 in
theorem outerLow1C60000Prefix906 : ForTilts 8290 45000 150000 60000 true Batch.outerEngine Series.outerLow_1
    ((Series.outerLow_1.t₀ :: Series.outerLow_1.ts).take 28) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow1C60000T0.result)
    BlockOuterLow1C60000T14.result

set_option maxRecDepth 8192 in
theorem outerLow3C70000Prefix906 : ForTilts 5740 45000 150000 70000 true Batch.outerEngine Series.outerLow_3
    ((Series.outerLow_3.t₀ :: Series.outerLow_3.ts).take 14) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow3C70000T0.result)
    BlockOuterLow3C70000T7.result

end N18.Radial.Fast
