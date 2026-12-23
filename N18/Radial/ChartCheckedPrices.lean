import N18.Radial.ChartDataOuterLow0C68000T224
import N18.Radial.ChartDataOuterLow0C70000T192
import N18.Radial.ChartDataOuterLow0C70000T208
import N18.Radial.ChartDataOuterLow0C70000T224
import N18.Radial.ChartDataOuterLow1C66000T84
import N18.Radial.ChartDataOuterLow1C66000T98
import N18.Radial.ChartDataOuterLow1C68000T70
import N18.Radial.ChartDataOuterLow1C68000T84
import N18.Radial.ChartDataOuterLow1C68000T98
import N18.Radial.ChartDataOuterLow1C70000T84
import N18.Radial.ChartDataOuterLow1C70000T98
import N18.Radial.ChartDataOuterLow2C60000T0
import N18.Radial.ChartDataOuterLow2C60000T10
import N18.Radial.ChartDataOuterLow2C60000T20
import N18.Radial.ChartDataOuterLow2C61666T20
import N18.Radial.ChartDataOuterLow2C63333T10
import N18.Radial.ChartDataOuterLow2C63333T20
import N18.Radial.ChartDataOuterLow3C61250T14
import N18.Radial.ChartDataOuterLow3C66250T0
import N18.Radial.ChartDataOuterLow3C66250T7
import N18.Radial.ChartDataOuterLow3C66250T14
import N18.Radial.ChartDataOuterLow3C68750T7
import N18.Radial.ChartDataOuterLow3C68750T14
import N18.Radial.ChartOuterLastComplete
import N18.Radial.ChartCheckedCoast

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


set_option maxRecDepth 8192 in
theorem outerLow0C68000 : ForTilts 9020 45000 150000 68000 true Batch.outerEngine Series.outerLow_0
    (Series.outerLow_0.t₀ :: Series.outerLow_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLow0C68000Prefix988)
    BlockOuterLow0C68000T224.result

set_option maxRecDepth 8192 in
theorem outerLow0C70000 : ForTilts 9020 45000 150000 70000 true Batch.outerEngine Series.outerLow_0
    (Series.outerLow_0.t₀ :: Series.outerLow_0.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow0C70000Prefix988)
    BlockOuterLow0C70000T192.result)
    BlockOuterLow0C70000T208.result)
    BlockOuterLow0C70000T224.result

set_option maxRecDepth 8192 in
theorem outerLow1C66000 : ForTilts 8290 45000 150000 66000 true Batch.outerEngine Series.outerLow_1
    (Series.outerLow_1.t₀ :: Series.outerLow_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C66000Prefix988)
    BlockOuterLow1C66000T84.result)
    BlockOuterLow1C66000T98.result

set_option maxRecDepth 8192 in
theorem outerLow1C68000 : ForTilts 8290 45000 150000 68000 true Batch.outerEngine Series.outerLow_1
    (Series.outerLow_1.t₀ :: Series.outerLow_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C68000Prefix988)
    BlockOuterLow1C68000T70.result)
    BlockOuterLow1C68000T84.result)
    BlockOuterLow1C68000T98.result

set_option maxRecDepth 8192 in
theorem outerLow1C70000 : ForTilts 8290 45000 150000 70000 true Batch.outerEngine Series.outerLow_1
    (Series.outerLow_1.t₀ :: Series.outerLow_1.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow1C70000Prefix988)
    BlockOuterLow1C70000T84.result)
    BlockOuterLow1C70000T98.result

set_option maxRecDepth 8192 in
theorem outerLow2C60000 : ForTilts 7010 45000 150000 60000 true Batch.outerEngine Series.outerLow_2
    (Series.outerLow_2.t₀ :: Series.outerLow_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow2C60000T0.result)
    BlockOuterLow2C60000T10.result)
    BlockOuterLow2C60000T20.result

set_option maxRecDepth 8192 in
theorem outerLow2C61666 : ForTilts 7010 45000 150000 61666 true Batch.outerEngine Series.outerLow_2
    (Series.outerLow_2.t₀ :: Series.outerLow_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLow2C61666Prefix988)
    BlockOuterLow2C61666T20.result

set_option maxRecDepth 8192 in
theorem outerLow2C63333 : ForTilts 7010 45000 150000 63333 true Batch.outerEngine Series.outerLow_2
    (Series.outerLow_2.t₀ :: Series.outerLow_2.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow2C63333Prefix969)
    BlockOuterLow2C63333T10.result)
    BlockOuterLow2C63333T20.result

set_option maxRecDepth 8192 in
theorem outerLow3C61250 : ForTilts 5740 45000 150000 61250 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (outerLow3C61250Prefix927)
    BlockOuterLow3C61250T14.result

set_option maxRecDepth 8192 in
theorem outerLow3C66250 : ForTilts 5740 45000 150000 66250 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (BlockOuterLow3C66250T0.result)
    BlockOuterLow3C66250T7.result)
    BlockOuterLow3C66250T14.result

set_option maxRecDepth 8192 in
theorem outerLow3C68750 : ForTilts 5740 45000 150000 68750 true Batch.outerEngine Series.outerLow_3
    (Series.outerLow_3.t₀ :: Series.outerLow_3.ts) := by
  exact ForTilts.append _ _ _ _ _ _ _
    (ForTilts.append _ _ _ _ _ _ _
    (outerLow3C68750Prefix927)
    BlockOuterLow3C68750T7.result)
    BlockOuterLow3C68750T14.result

end N18.Radial.Fast

namespace N18.Radial.Fast
open N18.Interpolation.LabelLaw.Ball.Chart Series Batch

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem outerLow_0_complete : Complete 45000 150000 true outerEngine outerLow_0 :=
  complete 9020 45000 150000 true outerEngine outerLow_0 (by decide +kernel) (by decide)
  (ForBiases.cons _ _ _ _ _ _ outerLow0C60000
  (ForBiases.cons _ _ _ _ _ _ outerLow0C62000
  (ForBiases.cons _ _ _ _ _ _ outerLow0C64000
  (ForBiases.cons _ _ _ _ _ _ outerLow0C66000
  (ForBiases.cons _ _ _ _ _ _ outerLow0C68000
  (ForBiases.cons _ _ _ _ _ _ outerLow0C70000
  (ForBiases.empty _ _ _ _ _ _)))))))

theorem outerLow_1_complete : Complete 45000 150000 true outerEngine outerLow_1 :=
  complete 8290 45000 150000 true outerEngine outerLow_1 (by decide +kernel) (by decide)
  (ForBiases.cons _ _ _ _ _ _ outerLow1C60000
  (ForBiases.cons _ _ _ _ _ _ outerLow1C62000
  (ForBiases.cons _ _ _ _ _ _ outerLow1C64000
  (ForBiases.cons _ _ _ _ _ _ outerLow1C66000
  (ForBiases.cons _ _ _ _ _ _ outerLow1C68000
  (ForBiases.cons _ _ _ _ _ _ outerLow1C70000
  (ForBiases.empty _ _ _ _ _ _)))))))

theorem outerLow_2_complete : Complete 45000 150000 true outerEngine outerLow_2 :=
  complete 7010 45000 150000 true outerEngine outerLow_2 (by decide +kernel) (by decide)
  (ForBiases.cons _ _ _ _ _ _ outerLow2C60000
  (ForBiases.cons _ _ _ _ _ _ outerLow2C61666
  (ForBiases.cons _ _ _ _ _ _ outerLow2C63333
  (ForBiases.cons _ _ _ _ _ _ outerLow2C65000
  (ForBiases.cons _ _ _ _ _ _ outerLow2C66666
  (ForBiases.cons _ _ _ _ _ _ outerLow2C68333
  (ForBiases.cons _ _ _ _ _ _ outerLow2C70000
  (ForBiases.empty _ _ _ _ _ _))))))))

theorem outerLow_3_complete : Complete 45000 150000 true outerEngine outerLow_3 :=
  complete 5740 45000 150000 true outerEngine outerLow_3 (by decide +kernel) (by decide)
  (ForBiases.cons _ _ _ _ _ _ outerLow3C60000
  (ForBiases.cons _ _ _ _ _ _ outerLow3C61250
  (ForBiases.cons _ _ _ _ _ _ outerLow3C62500
  (ForBiases.cons _ _ _ _ _ _ outerLow3C63750
  (ForBiases.cons _ _ _ _ _ _ outerLow3C65000
  (ForBiases.cons _ _ _ _ _ _ outerLow3C66250
  (ForBiases.cons _ _ _ _ _ _ outerLow3C67500
  (ForBiases.cons _ _ _ _ _ _ outerLow3C68750
  (ForBiases.cons _ _ _ _ _ _ outerLow3C70000
  (ForBiases.empty _ _ _ _ _ _))))))))))

theorem outerLow_complete : outerEngine.Upper outerLow 45000 150000 := by
  apply fullyUpper
  intro B h
  change B ∈ [outerLow_0,outerLow_1,outerLow_2,outerLow_3] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact outerLow_0_complete
  · exact outerLow_1_complete
  · exact outerLow_2_complete
  · exact outerLow_3_complete

end N18.Radial.Fast

namespace N18.Interpolation.LabelLaw.Ball.Chart.Curvature
open N18.Radial.Fast

/-- Both outer price grids, including all the lower and upper cut vertices. -/
theorem outerPrices : OuterPrices :=
  ⟨outerLow_complete, outerLast_complete⟩

theorem outerLarger (f : OuterFirst) (m : OuterNodes) : Bridge.largerChecks :=
  (outerPrices.valid f m).valid

theorem outerProjective (f : OuterFirst) (m : OuterNodes) (s : Bridge.smallChecks)
    {p : ℝ} (l : 53/100 ≤ p) (u : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  Bridge.projective_of_sizes s (outerLarger f m) l u

end N18.Interpolation.LabelLaw.Ball.Chart.Curvature
