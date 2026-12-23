import N18.Radial.ChartLatitudeArea

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Area
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem chain_rows (g : Mesh.Panel) (hs : g.heights.IsChain (· < ·))
    (a b : ℕ) : (rows g a b).Nodup := by
  have hp : g.heights.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hs
  have hd : g.heights.Nodup := hp.imp (fun h => Nat.ne_of_lt h)
  exact hd.filter _

theorem ridge_rows : p88_3.heights.IsChain (· < ·) := by decide +kernel
theorem crest_rows : p88_4.heights.IsChain (· < ·) := by decide +kernel


end Chart.Latitude.Area
end
end N18.Interpolation.LabelLaw.Ball
