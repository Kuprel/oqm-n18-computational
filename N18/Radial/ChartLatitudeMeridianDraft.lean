import N18.Radial.ChartLatitudeMeridianTrim2

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial
section
namespace Chart.First.Inland.DraftPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack
open ParkPack (Tree)
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- Attempt the unrefined secondary fences first. The fallback refines
the same tree with the requested level. Both branches prove the full box. -/
def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  (TrimPack.feasible x y a b &&
    TrimPack.bounded rows x y a b n j k 0 (js.take 1) c) ||
  TrimPack.wind rows x y a b n j k g js c

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  rw [wind, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with h | h
  · exact TrimPack.bounded_ok hv n j k 0 (js.take 1) u h.2
  exact TrimPack.wind_okDawn hv n j k g js u h

end Chart.First.Inland.DraftPack
end
end N18.Interpolation.LabelLaw.Ball
