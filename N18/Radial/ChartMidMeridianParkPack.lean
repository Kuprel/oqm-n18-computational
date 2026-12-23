import N18.Radial.ChartMidMeridianParkCell

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.ParkPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192


variable {P : PatchBox} {rows : List FareRow} {t : Joint.Shore.Boost}
  {x y a b n k : ℕ} {ss : List Fence} {W : Walk} {ws : List Lantern.Tariff}

theorem both {xs ys : List Lantern.Tariff} (l : Off xs) (r : Off ys) : Off (xs ++ ys) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (l v) (r v)

theorem prove (hv : ∀ q ∈ rows, FareRow.valid q)
    (hd : (Joint.plan ss W).valid = true) {u : Tree} (sub : fees u ⊆ ws)
    (hc : runAt rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b u = true) :
    Off (fees u) ∧ (Off ws → Area.Done x y a b) := by
  induction u generalizing a b x y with
  | leaf ts => exact cell hv hd sub hc
  | above z l r il ir =>
    rw [runAt,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨both hl.1 hr.1,fun o => Area.above (hl.2 o) (hr.2 o)⟩
  | across z l r il ir =>
    rw [runAt,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨both hl.1 hr.1,fun o => Area.across (hl.2 o) (hr.2 o)⟩

theorem ok (hv : ∀ q ∈ rows, FareRow.valid q) (n j k : ℕ) (u : Tree)
    (hc : run rows x y a b n j k u = true) : Area.Done x y a b := by
  simp only [run,Bool.and_eq_true] at hc
  have h := prove (u := u) hv hc.1 (List.Subset.refl (fees u)) hc.2
  intro p u E hp hq ht z m he
  exact h.2 h.1 hp hq ht z m he

end Chart.First.Inland.ParkPack
end
end N18.Interpolation.LabelLaw.Ball
