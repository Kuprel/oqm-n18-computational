import N18.Radial.ChartMidMeridianPactPaidAt
import N18.Radial.ChartMidMeridianHarborWing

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

def examine (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan)
    (t : Joint.Shore.Boost) (n k : ℕ) (s : Store) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b : ℕ) (ts : List Stamp) :=
    let R := RoutePack.patch x y a b
    decide (y < 990000) && within P R && HarborPack.valid rows y a b n x ts &&
      Joint.Pledge.finish bank U (Joint.frameOf R).baseFrame (First.Inland.Arch.books (Joint.frameOf P))
        d t.level k s (ts.map Stamp.tariff)

variable {P : PatchBox} {rows : Harbor.Sheet} {t : Joint.Shore.Boost}
  {x y a b n k : ℕ} {ss : List Fence} {W : Walk} {ws : List Lantern.Tariff}
  {ts : List Stamp}

theorem cell (hv : ∀ q ∈ rows, Paid q)
    (hd : (Joint.plan ss W).valid = true)
    (sub : fees (.leaf ts) ⊆ ws)
    (hc : examine rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b ts = true) :
    Off (fees (.leaf ts)) ∧ (Off ws → Area.Done x y a b) := by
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
    trial hd hc.1.1.2 sub off hf hp h.2 ht hi ?_ ?_ he
  · simpa only [RoutePack.patch,Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using m
  simpa only [RoutePack.patch,Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using z.1

def seek (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan)
    (t : Joint.Shore.Boost) (n k : ℕ) (s : Store) (U : TinyNative.Cells)
    (v : Mint.Board) (a b : ℕ) : List ℕ → ℕ → ℕ → List Stamp → Bool
  | [], _, _, _ => false
  | j :: js, x, y, ts =>
    examine rows P d (rise t (j%10)) n k s U v x y a b ts ||
      if js.isEmpty then false else
      if j < 10 then seek rows P d t n k s U v a b js x y ts else
      let z := edgeAt x ts
      seek rows P d t n k s U v a b js x z (ts.take (divide ts)) &&
      seek rows P d t n k s U v a b js z y (ts.drop (divide ts))

theorem tested {j : ℕ} (hv : ∀ q ∈ rows, Paid q)
    (hd : (Joint.plan ss W).valid = true) (sub : ts.map Stamp.tariff ⊆ ws)
    (hc : examine rows P (Joint.plan ss W) (rise t j) n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) x y a b ts = true) :
    Off (ts.map Stamp.tariff) ∧ (Off ws → Area.Done x y a b) := by
  exact cell (t := rise t j) (P := P) (ts := ts) (n := n) (k := k) hv hd sub hc

theorem seek_ok (hv : ∀ q ∈ rows, Paid q)
    (hd : (Joint.plan ss W).valid = true) (sub : ts.map Stamp.tariff ⊆ ws) {js : List ℕ}
    (hc : seek rows P (Joint.plan ss W) t n k (stage P (Joint.plan ss W) t ws)
      (db a b) (board (db a b)) a b js x y ts = true) :
    Off (ts.map Stamp.tariff) ∧ (Off ws → Area.Done x y a b) := by
  induction js generalizing x y ts with
  | nil => simp [seek] at hc
  | cons j js ih =>
    rw [seek,Bool.or_eq_true] at hc
    rcases hc with h|h
    · exact tested hv hd sub h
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
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Area.above (hl.2 o) (hr.2 o)⟩

def tracePath (js : List ℕ) (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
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


theorem certified {js : List ℕ} (hv : ∀ q ∈ rows, Paid q)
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
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Area.above (hl.2 o) (hr.2 o)⟩
  | across z l r il ir =>
    rw [tracePath,Bool.and_eq_true] at hc
    rw [fees] at sub ⊢
    have hl := il (fun _ h => sub (List.mem_append_left _ h)) hc.1
    have hr := ir (fun _ h => sub (List.mem_append_right _ h)) hc.2
    exact ⟨ParkPack.both hl.1 hr.1,fun o => Area.across (hl.2 o) (hr.2 o)⟩

def wing (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := ShorePack.tune j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Park.prepare v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && tracePath js rows P d t n k s U.read v x y a b c

theorem wing_ok (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wing rows x y a b n j k g js u = true) : Area.Done x y a b := by
  simp only [wing,Bool.and_eq_true] at hc
  have h := certified (P := RoutePack.patch x y a b) (ss := ShorePack.near j) (W := HarborPack.revise b j g)
    (t := ShorePack.tune j) (x := x) (y := y) (a := a) (b := b) (n := n) (k := k) (js := js) (u := u) hv hc.1 (List.Subset.refl (fees u)) hc.2
  intro p u E hp hq ht z m he
  exact h.2 h.1 hp hq ht z m he

end Chart.First.Inland.PledgePack
end
end N18.Interpolation.LabelLaw.Ball
