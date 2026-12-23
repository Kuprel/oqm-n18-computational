import N18.Radial.ChartLatitudeMeridianNativeBill2

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.FoamBillPack
open SignedPack
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack RoutePack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Joint Joint.Signed
set_option maxHeartbeats 3600000


def trial (rows : Harbor.Sheet) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  decide (y < 990000) && NativeBill.valid rows y a b n x ts &&
    SwellPack.fast U bank x y a b ts s ns

def trySplit (rows : Harbor.Sheet) (U : TinyNative.Cells) (bank : Mint.Board)
    (a b n : ℕ) (ns : List ℕ) : List ℕ → ℕ → ℕ → List Stamp → Bool
  | [], _, _, _ => false
  | s::ss, x, y, ts =>
    trial rows U bank x y a b n ts s ns ||
    (if ss.isEmpty then false else
      trySplit rows U bank a b n ns ss x (middle x ts) (ts.take (ts.length/2)) &&
      trySplit rows U bank a b n ns ss (middle x ts) y (ts.drop (ts.length/2)))

def chain (rows : Harbor.Sheet) (U : TinyNative.Cells) (bank : Mint.Board)
    (y a b n : ℕ) (ss ns : List ℕ) : ℕ → List Section → Bool
  | _, [] => false
  | x, u :: us => trySplit rows U bank a b n ns ss x u.stop u.ts &&
    (if us.isEmpty then decide (u.stop = y) else chain rows U bank y a b n ss ns u.stop us)

def adaptive (rows : Harbor.Sheet) (x y a b n : ℕ) (ss ns : List ℕ) (us : List Section) :=
  let U := matrix a b
  chain rows U.read (board U.read) y a b n ss ns x us

variable {x y a b n : ℕ} {ns ss : List ℕ} {ts : List Stamp} {rows : Harbor.Sheet}

theorem wholePiece (hv : ∀ q ∈ rows, Paid q)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Latitude.Dawn.Done x y a b := by
  obtain ⟨t,hf⟩ := SwellPack.fast_spec (x:=x) (y:=y) (a:=a) (b:=b) (ts:=ts) (s:=s) (ns:=ns)
  simp only [trial,Bool.and_eq_true,hf,NativeBill.valid_eq] at h
  exact wholeRegion (P := patch x y a b) rfl (of_decide_eq_true h.1.1)
    h.2 (HarborPack.ready hv h.1.2)

theorem splitOk (hv : ∀ q ∈ rows, Paid q)
    (h : trySplit rows (matrix a b).read (board (matrix a b).read) a b n ns ss x y ts = true) :
    Latitude.Dawn.Done x y a b := by
  induction ss generalizing x y ts with
  | nil => simp [trySplit] at h
  | cons s ss ih =>
    rw [trySplit,Bool.or_eq_true] at h
    rcases h with h|h
    · exact wholePiece hv h
    split at h
    · contradiction
    rw [Bool.and_eq_true] at h
    exact Latitude.Dawn.above (b := middle x ts) (ih h.1) (ih h.2)

theorem adaptiveOk (hv : ∀ q ∈ rows, Paid q) (n : ℕ) (ss ns : List ℕ) (us : List Section)
    (h : adaptive rows x y a b n ss ns us = true) : Latitude.Dawn.Done x y a b := by
  unfold adaptive at h
  induction us generalizing x with
  | nil => simp [chain] at h
  | cons u us ih =>
    rw [chain,Bool.and_eq_true] at h
    obtain ⟨hc,h⟩ := h
    have p : Latitude.Dawn.Done x u.stop a b := splitOk hv hc
    split at h
    · rw [← of_decide_eq_true h]
      exact @p
    intro p₀ t E hp hq ht hr hu he
    exact Latitude.Dawn.above (b := u.stop) p (ih h) hp hq ht hr hu he

end Chart.First.Inland.FoamBillPack
end
end N18.Interpolation.LabelLaw.Ball

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.CrosswindPack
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
    decide (y < 990000) && within P R && NativeBill.valid rows y a b n x ts &&
      Joint.Pledge.savedGale bank U (Joint.frameOf R).baseFrame (First.Inland.Arch.books (Joint.frameOf P))
        d t.level k s (ts.map Stamp.tariff)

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


theorem seek_eq (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan)
    (t : Joint.Shore.Boost) (n k : ℕ) (s : Store) (U : TinyNative.Cells)
    (a b : ℕ) (js : List ℕ) (x y : ℕ) (ts : List Stamp) :
    seek rows P d t n k s U (board U) a b js x y ts =
      WhorlPack.seek rows P d t n k s U (board U) a b js x y ts := by
  induction js generalizing x y ts with
  | nil => rfl
  | cons _ _ ih =>
    simp only [seek,WhorlPack.seek,examine,WhorlPack.examine,NativeBill.valid_eq,ih]

theorem trace_eq (js : List ℕ) (rows : Harbor.Sheet) (P : PatchBox)
    (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
    (n k : ℕ) (s : Store) (U : TinyNative.Cells)
    (x y a b : ℕ) (u : Tree) :
    tracePath js rows P d t n k s U (board U) x y a b u =
      WhorlPack.tracePath js rows P d t n k s U (board U) x y a b u := by
  induction u generalizing U x y a b with
  | leaf ts => exact seek_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | above z l r il ir =>
    simp only [tracePath,WhorlPack.tracePath,il,ir]
  | across z l r il ir =>
    simp only [tracePath,WhorlPack.tracePath,il,ir]

variable {rows : Harbor.Sheet} {x y a b : ℕ}

def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := PledgePack.mild j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Pledge.fastStart v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && tracePath js rows P d t n k s U.read v x y a b c

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply WhorlPack.wind_okDawn hv n j k g js u
  simpa only [wind,WhorlPack.wind,trace_eq] using hc

end Chart.First.Inland.CrosswindPack

end
end N18.Interpolation.LabelLaw.Ball
