import N18.Radial.ChartFirstInlandRun1771
import N18.Radial.ChartFirstInlandSweep36
import N18.Radial.ChartLatitudeDawnLower

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem upper : Done 999815 1000000 5000 60000 :=
  across Sweep36.done from6000

theorem upperRuns : Covers 1521 7804 := row upper (by decide +kernel)

theorem allRuns : Covers 0 7804 := chain lowerRuns upperRuns

theorem allBias : Done 999815 1000000 1000 60000 :=
  across (restrict lower (by decide) (by decide)) upper

theorem bounds :
    Mosaic.row152.runs.all (fun u => decide (u.start + u.n ≤ 7804)) = true := by
  decide +kernel

theorem whole {u : Mosaic.Run} (hu : u ∈ Mosaic.row152.runs)
    {k : ℕ} (hk : k < u.n)
    {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) (h : Mosaic.InCell Mosaic.row152 u k t (2*p-1))
    (he : Shape E) : Offers.paid hp hq ht E := by
  have e := of_decide_eq_true (List.all_eq_true.mp bounds u hu)
  exact allRuns u hu k hk (Nat.zero_le _) (by omega) hp hq ht h he

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball
