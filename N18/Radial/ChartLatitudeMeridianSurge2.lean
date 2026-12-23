import N18.Radial.ChartLatitudeMeridianAdaptive
import N18.Radial.ChartMidMeridianBriskPack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.SurgePack
open SignedPack
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack RoutePack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Joint Joint.Signed
set_option maxHeartbeats 1400000


@[noinline] def fast (U : TinyNative.Cells) (bank : Mint.Board) (x y a b : ℕ)
    (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  let d := Joint.plan (near s) (far b s)
  let v := Joint.frameOf (patch x y a b)
  let D := (TinyNative.stash Tiny.Pole.Native.table).val
  let book := Brisk.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let shelf := Sail.cache D v.baseFrame book
  let start := FastMint.loop bank (TinyNative.stash Tiny.Wing.capacity).val shelf (fun _ => 0) 0
  let ws := ts.map Stamp.tariff
  let a := TinyNative.Delta.rat v.baseFrame.c.a
  let b := TinyNative.Delta.rat v.baseFrame.c.b
  let q := Brisk.run bank a b (TinyNative.tabulate (Lantern.global ws)).get start (rounds s)
  let t := tune s q
  d.valid && (decide (0 ≤ t.u) && reaches t.u 0 t.ss && Joint.Firth.below t.u (Tally.view q).main &&
    Conifer.run bank U a b ns (Joint.Firth.revive v.baseFrame (First.Inland.Arch.books v) t.ss q)
      [Joint.Signed.rebate ws (Joint.Signed.factor (Tally.view q).main)])

def trial (rows : List FareRow) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  decide (y < 990000) && LanternPack.valid rows y a b n x ts &&
    fast U bank x y a b ts s ns


theorem fast_eq : fast = SignedPack.proofAt := by
  funext U bank x y a b ts s ns
  simp only [fast,SignedPack.proofAt,Brisk.build_eq,Brisk.run_eq,Conifer.apply]
  rfl

theorem trial_eq : trial = SignedPack.trial := by
  funext rows U bank x y a b n ts s ns
  simp only [trial,SignedPack.trial,fast_eq]

def split (rows : List FareRow) (U : TinyNative.Cells) (bank : Mint.Board)
    (a b n : ℕ) (ns : List ℕ) : List ℕ → ℕ → ℕ → List Stamp → Bool
  | [], _, _, _ => false
  | s::ss, x, y, ts =>
    trial rows U bank x y a b n ts s ns ||
    (if ss.isEmpty then false else
      split rows U bank a b n ns ss x (middle x ts) (ts.take (ts.length/2)) &&
      split rows U bank a b n ns ss (middle x ts) y (ts.drop (ts.length/2)))

def link (rows : List FareRow) (U : TinyNative.Cells) (bank : Mint.Board)
    (y a b n : ℕ) (ss ns : List ℕ) : ℕ → List Section → Bool
  | _, [] => false
  | x, u :: us => split rows U bank a b n ns ss x u.stop u.ts &&
    (if us.isEmpty then decide (u.stop = y) else link rows U bank y a b n ss ns u.stop us)

def check (rows : List FareRow) (x y a b n : ℕ) (ss ns : List ℕ) (us : List Section) :=
  let U := matrix a b
  link rows U.read (board U.read) y a b n ss ns x us


theorem split_eq (rows : List FareRow) (U : TinyNative.Cells) (bank : Mint.Board)
    (a b n : ℕ) (ns ss : List ℕ) (x y : ℕ) (ts : List Stamp) :
    split rows U bank a b n ns ss x y ts = trySplit rows U bank a b n ns ss x y ts := by
  induction ss generalizing x y ts with
  | nil => rfl
  | cons s ss ih => simp only [split,trySplit,trial_eq,ih]

theorem link_eq (rows : List FareRow) (U : TinyNative.Cells) (bank : Mint.Board)
    (y a b n : ℕ) (ss ns : List ℕ) (x : ℕ) (us : List Section) :
    link rows U bank y a b n ss ns x us = chain rows U bank y a b n ss ns x us := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih => simp only [link,chain,split_eq,ih]

theorem checked {x y a b : ℕ} {rows : List FareRow} (hv : ∀ q ∈ rows, FareRow.valid q)
    (n : ℕ) (ss ns : List ℕ) (us : List Section)
    (h : check rows x y a b n ss ns us = true) : Latitude.Dawn.Done x y a b := by
  apply adaptiveOk hv n ss ns us
  simpa only [check,adaptive,link_eq] using h

end Chart.First.Inland.SurgePack
end
end N18.Interpolation.LabelLaw.Ball
