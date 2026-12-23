import N18.Radial.ChartMidMeridianParkSeek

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


def tracePath (js : List ℕ) (rows : List FareRow) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
    (n k : ℕ) (s : Store) : TinyNative.Cells → Mint.Board → ℕ → ℕ → ℕ → ℕ → Tree → Bool
  | U, bank, x, y, a, b, .leaf ts => seek rows P d t n k s U bank a b js x y ts
  | U, bank, x, y, a, b, .above z l r =>
    tracePath js rows P d t n k s U bank x z a b l &&
    tracePath js rows P d t n k s U bank z y a b r
  | _, _, x, y, a, b, .across z l r =>
    let V := ShorePack.matrix a z
    let W := ShorePack.matrix z b
    tracePath js rows P d t n k s V.read (board V.read) x y a z l &&
    tracePath js rows P d t n k s W.read (board W.read) x y z b r


variable {P : PatchBox} {rows : List FareRow} {t : Joint.Shore.Boost}
  {x y a b n k : ℕ} {ss : List Fence} {W : Walk} {ws : List Lantern.Tariff}

theorem certified {js : List ℕ} (hv : ∀ q ∈ rows, FareRow.valid q)
    (hd : (Joint.plan ss W).valid = true) {u : Tree} (sub : fees u ⊆ ws)
    (hc : tracePath js rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b u = true) :
    Off (fees u) ∧ (Off ws → Area.Done x y a b) := by
  induction u generalizing a b x y with
  | leaf ts => exact seek_ok hv hd sub hc
  | above z l r il ir =>
    rw [tracePath,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨both hl.1 hr.1,fun o => Area.above (hl.2 o) (hr.2 o)⟩
  | across z l r il ir =>
    rw [tracePath,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨both hl.1 hr.1,fun o => Area.across (hl.2 o) (hr.2 o)⟩

def scout (rows : List FareRow) (x y a b n j k : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (ShorePack.far b j)
  let t := ShorePack.tune j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Park.prepare v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && tracePath js rows P d t n k s U.read v x y a b c

theorem scout_ok (hv : ∀ q ∈ rows, FareRow.valid q) (n j k : ℕ) (js : List ℕ) (u : Tree)
    (hc : scout rows x y a b n j k js u = true) : Area.Done x y a b := by
  simp only [scout,Bool.and_eq_true] at hc
  have h := certified (P := RoutePack.patch x y a b) (ss := ShorePack.near j) (W := ShorePack.far b j)
    (t := ShorePack.tune j) (x := x) (y := y) (a := a) (b := b) (n := n) (k := k) (js := js) (u := u) hv hc.1 (List.Subset.refl (fees u)) hc.2
  intro p u E hp hq ht z m he
  exact h.2 h.1 hp hq ht z m he

end Chart.First.Inland.ParkPack
end
end N18.Interpolation.LabelLaw.Ball
