import N18.Radial.ChartMidMeridianGalePack
import N18.Radial.ChartLatitudeDawn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.PledgePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

variable {P : PatchBox} {rows : Harbor.Sheet} {t : Joint.Shore.Boost}
  {x y a b n k : ℕ} {ss : List Fence} {W : Walk} {ws : List Lantern.Tariff}
  {ts : List Stamp}

theorem cellDawn (hv : ∀ q ∈ rows, Paid q)
    (hd : (Joint.plan ss W).valid = true)
    (sub : fees (.leaf ts) ⊆ ws)
    (hc : examine rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b ts = true) :
    Off (fees (.leaf ts)) ∧ (Off ws → Latitude.Dawn.Done x y a b) := by
  simp only [examine,Bool.and_eq_true] at hc
  have hf := HarborPack.ready hv hc.1.2
  refine ⟨hf.2,?_⟩
  intro off p u E hp h ht z m he
  have hi : u < 99/100 := by
    have e : (y:ℝ) < 990000 := by exact_mod_cast of_decide_eq_true hc.1.1.1
    have g := z.1.2
    unfold Mesh.rad at g
    linarith
  have trial : Joint.Pledge.send P (RoutePack.patch x y a b) (Joint.plan ss W) t k (ts.map Stamp.tariff)
      (stage P (Joint.plan ss W) t ws) = true := by
    have me : matrix (RoutePack.patch x y a b) = db a b := rfl
    simp only [Joint.Pledge.send,me]
    exact hc.2
  refine Joint.Pledge.proved (P := P) (R := RoutePack.patch x y a b) (ws := ws)
    (xs := ts.map Stamp.tariff) (ss := ss) (W := W) (tune := t) (n := k)
    trial hd hc.1.1.2 sub off hf hp h ht hi ?_ ?_ he
  · simpa only [RoutePack.patch,Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using m
  simpa only [RoutePack.patch,Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using z.1

theorem testedDawn {j : ℕ} (hv : ∀ q ∈ rows, Paid q)
    (hd : (Joint.plan ss W).valid = true) (sub : ts.map Stamp.tariff ⊆ ws)
    (hc : examine rows P (Joint.plan ss W) (rise t j) n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b ts = true) :
    Off (ts.map Stamp.tariff) ∧ (Off ws → Latitude.Dawn.Done x y a b) := by
  exact cellDawn (t := rise t j) (P := P) (ts := ts) (n := n) (k := k) hv hd sub hc

theorem seek_okDawn (hv : ∀ q ∈ rows, Paid q)
    (hd : (Joint.plan ss W).valid = true) (sub : ts.map Stamp.tariff ⊆ ws) {js : List ℕ}
    (hc : seek rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) a b js x y ts = true) :
    Off (ts.map Stamp.tariff) ∧ (Off ws → Latitude.Dawn.Done x y a b) := by
  induction js generalizing x y ts with
  | nil => simp [seek] at hc
  | cons j js ih =>
    rw [seek,Bool.or_eq_true] at hc
    rcases hc with h|h
    · exact testedDawn hv hd sub h
    split at h
    · contradiction
    split at h
    · exact ih sub h
    rw [Bool.and_eq_true] at h
    have e : ts.map Stamp.tariff = (ts.take (divide ts)).map Stamp.tariff ++
        (ts.drop (divide ts)).map Stamp.tariff := by rw [← List.map_append,List.take_append_drop]
    rw [e] at sub ⊢
    have hl := ih (fun _ h => sub (List.mem_append_left _ h)) h.1
    have hr := ih (fun _ h => sub (List.mem_append_right _ h)) h.2
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Latitude.Dawn.above (hl.2 o) (hr.2 o)⟩

theorem certifiedDawn {js : List ℕ} (hv : ∀ q ∈ rows, Paid q)
    (hd : (Joint.plan ss W).valid = true) {u : Tree} (sub : fees u ⊆ ws)
    (hc : tracePath js rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b u = true) :
    Off (fees u) ∧ (Off ws → Latitude.Dawn.Done x y a b) := by
  induction u generalizing a b x y with
  | leaf ts => exact seek_okDawn hv hd sub hc
  | above z l r il ir =>
    rw [tracePath,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Latitude.Dawn.above (hl.2 o) (hr.2 o)⟩
  | across z l r il ir =>
    rw [tracePath,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Latitude.Dawn.across (hl.2 o) (hr.2 o)⟩

end Chart.First.Inland.PledgePack

namespace Chart.First.Inland.CratePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem wing_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wing rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  simp only [wing,trace_eq,Bool.and_eq_true] at hc
  have h := PledgePack.certifiedDawn (P := RoutePack.patch x y a b) (ss := ShorePack.near j) (W := HarborPack.revise b j g)
    (t := PledgePack.mild j) (x := x) (y := y) (a := a) (b := b) (n := n) (k := k) (js := js) (u := u) hv hc.1 (List.Subset.refl (fees u)) hc.2
  intro p u E hp hq ht z m he
  exact h.2 h.1 hp hq ht z m he

end Chart.First.Inland.CratePack

namespace Chart.First.Inland.CratePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem swift_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : swift rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply wing_okDawn hv n j k g js u
  simpa only [swift,wing,Joint.Pledge.fastStart_eq] using hc

end Chart.First.Inland.CratePack

namespace Chart.First.Inland.GalePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply CratePack.swift_okDawn hv n j k g js u
  simpa only [wind,CratePack.swift,trace_eq] using hc

end Chart.First.Inland.GalePack

end
end N18.Interpolation.LabelLaw.Ball
