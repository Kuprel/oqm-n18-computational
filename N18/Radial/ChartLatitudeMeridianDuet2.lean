import N18.Radial.ChartLatitudeMeridianDraft

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section
namespace Chart.First.Inland.DuetPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack
open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
open ParkPack (Tree fees db Off both)
set_option maxHeartbeats 620000
set_option maxRecDepth 8192

abbrev Check := TinyNative.Cells → Mint.Board → ℕ → ℕ → ℕ → ℕ → List Stamp → Bool

def Honest (ws : List Lantern.Tariff) (f : Check) : Prop :=
  ∀ {x y a b : ℕ} {ts : List Stamp}, ts.map Stamp.tariff ⊆ ws →
    f (db a b) (board (db a b)) x y a b ts = true →
    Off (ts.map Stamp.tariff) ∧ (Off ws → Latitude.Dawn.Done x y a b)

/-- Keep the starting calculation for a whole tree. The second one is
only forced if a leaf calls for the finer secondary intervals. -/
@[noinline] def engine (rows : Harbor.Sheet) (P : PatchBox)
    (biasMax n j k g : ℕ) (js : List ℕ) (ws : List Lantern.Tariff) : Check :=
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise biasMax j g)
  let t := PledgePack.mild j
  let h := Joint.frameOf P
  let s := Thunk.mk fun _ => Joint.Pledge.fastStart (board (matrix P))
    h.baseFrame (First.Inland.Arch.books h) d t.n ws
  let ready := Thunk.mk fun _ => d.valid &&
    decide (s.get.lots.length ≤ 8200 ∧ s.get.seed.main.kept.length ≤ 2100)
  fun U bank x y a b ts =>
    ready.get && CrosswindPack.seek rows P d t n k s.get U bank a b js x y ts

variable {rows : Harbor.Sheet} {x y a b : ℕ} {ws : List Lantern.Tariff}

theorem engine_ok (hv : ∀ q ∈ rows, Paid q) (P : PatchBox)
    (biasMax n j k g : ℕ) (js : List ℕ) :
    Honest ws (engine rows P biasMax n j k g js ws) := by
  intro x y a b ts sub hc
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise biasMax j g)
  let t := PledgePack.mild j
  let h := Joint.frameOf P
  let s := Joint.Pledge.fastStart (board (matrix P)) h.baseFrame (First.Inland.Arch.books h)
    d t.n ws
  change (d.valid && decide (s.lots.length ≤ 8200 ∧ s.seed.main.kept.length ≤ 2100) &&
    CrosswindPack.seek rows P d t n k s (db a b) (board (db a b)) a b js x y ts) = true at hc
  simp only [Bool.and_eq_true] at hc
  have u := hc.2
  rw [CrosswindPack.seek_eq,WhorlPack.seek_eq,GalePack.seek_eq,CratePack.seek_eq] at u
  unfold s at u
  rw [Joint.Pledge.fastStart_eq] at u
  exact PledgePack.seek_okDawn (P := P) (t := t) (n := n) (k := k) (ts := ts)
    (js := js) hv hc.1.1 sub u

def route (f g : Check) : TinyNative.Cells → Mint.Board → ℕ → ℕ → ℕ → ℕ → Tree → Bool
  | U, bank, x, y, a, b, .leaf ts =>
    f U bank x y a b ts || g U bank x y a b ts
  | U, bank, x, y, a, b, .above z l r =>
    route f g U bank x z a b l && route f g U bank z y a b r
  | _, _, x, y, a, b, .across z l r =>
    let V := ShorePack.matrix a z
    let W := ShorePack.matrix z b
    route f g V.read (board V.read) x y a z l &&
    route f g W.read (board W.read) x y z b r

theorem route_ok {f g : Check} (hf : Honest ws f) (hg : Honest ws g) {u : Tree}
    (sub : fees u ⊆ ws)
    (hc : route f g (db a b) (board (db a b)) x y a b u = true) :
    Off (fees u) ∧ (Off ws → Latitude.Dawn.Done x y a b) := by
  induction u generalizing a b x y with
  | leaf ts =>
    rw [route, Bool.or_eq_true] at hc
    exact hc.elim (hf sub) (hg sub)
  | above z l r il ir =>
    rw [route,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Latitude.Dawn.above (hl.2 o) (hr.2 o)⟩
  | across z l r il ir =>
    rw [route,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Latitude.Dawn.across (hl.2 o) (hr.2 o)⟩

def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let ws := fees c
  let U := ShorePack.matrix a b
  let cheap := engine rows P b n j k 0 (js.take 1) ws
  let full := engine rows P b n j k g js ws
  route cheap full U.read (board U.read) x y a b c

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  let P := RoutePack.patch x y a b
  have h := route_ok (x := x) (y := y) (a := a) (b := b) (u := u)
    (engine_ok hv P b n j k 0 (js.take 1)) (engine_ok hv P b n j k g js)
    (List.Subset.refl (fees u)) hc
  intro p t E hp hq ht z m he
  exact h.2 h.1 hp hq ht z m he

end Chart.First.Inland.DuetPack
end
end N18.Interpolation.LabelLaw.Ball
