import N18.Radial.ChartMidMeridianConiferRegion
import N18.Radial.ChartMidMeridianLanternProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.ConiferPack
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers Tiny.Focus Tiny.Focus.LatitudeBand.Grid


open RoutePack TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Chart.Tiny.Focus.Ledger
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


open LanternPack

def run (rows : List FareRow) (x y a b n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  LanternPack.valid rows y a b n x ts && Joint.Forest.fly (patch x y a b)
    (upper s) (fun _ => lower s) (ts.map Stamp.tariff) ns

theorem ok {rows : List FareRow} {x y a b : ℕ} (hv : ∀ q ∈ rows, FareRow.valid q)
    (n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ)
    (hy : y < 990000) (hc : run rows x y a b n ts s ns = true) : Area.Done x y a b := by
  rw [run,Bool.and_eq_true] at hc
  exact Joint.Forest.region (P := patch x y a b) rfl hy hc.2 (LanternPack.ready hv hc.1)

end Chart.First.Inland.ConiferPack
end
end N18.Interpolation.LabelLaw.Ball
