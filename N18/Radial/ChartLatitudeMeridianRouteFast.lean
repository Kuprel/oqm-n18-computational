import N18.Radial.ChartLatitudeMeridianRoutePack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.RoutePack
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers Tiny.Focus Tiny.Focus.LatitudeBand.Grid


open TinyNative.Delta TinyNative.Delta.Shifted Chart.Tiny.Focus.Ledger
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

@[noinline] def save (n : ℕ) (f : ℕ → FareRow) : TinyNative.Box (ℕ → FareRow) :=
  let a := Array.ofFn fun i : Fin (n+1) => f i
  ⟨fun j => if h : j < n+1 then a[j]'(by simpa only [a,Array.size_ofFn] using h) else f j⟩

theorem save_eq (n : ℕ) (f : ℕ → FareRow) : (save n f).val = f := cache_eq n f

def sprint (rows : List FareRow) (x y a b n u v s k : ℕ) :=
  let P := patch x y a b
  let A := Ledger.selected rows (decode (n+1) u)
  let w := curve v
  checks P n (save n A).val w && Joint.fly P (upper s) (fun _ => lower s) w k

theorem sprint_ok {rows : List FareRow} (hv : ∀ q ∈ rows, FareRow.valid q)
    {x y a b : ℕ} (n u v s k : ℕ) (hy : y < 990000)
    (hc : sprint rows x y a b n u v s k = true) : Area.Done x y a b := by
  simp only [sprint,save_eq,Bool.and_eq_true,Joint.Minted.fly_eq] at hc
  exact Joint.Minted.region (P := patch x y a b) rfl hy hc.2 hc.1
    (fun t _ => Ledger.selected_valid hv _ t)


end Chart.First.Inland.RoutePack
end
end N18.Interpolation.LabelLaw.Ball
