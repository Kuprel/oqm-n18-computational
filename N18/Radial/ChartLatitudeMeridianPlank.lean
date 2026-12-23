import N18.Radial.ChartLatitudeMeridianPier
import N18.Radial.ChartLatitudeMeridianShare
import N18.Radial.ChartLatitudeMeridianCurrent
namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.PlankPack
open SignedPack
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack RoutePack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Joint Joint.Signed
set_option maxHeartbeats 3600000


/-- The low 16 bits set the number of rounds and near resolution.
The next three bits select which far rings to subdivide one level further. -/
def walk (b s : ℕ) := HarborPack.revise b (s%65536) ((s/65536)%8)

/-- Cached arc tables give the same list of primary cells. -/
def reset (g : Base) (r : TinyNative.Delta.Rates) (ss : List Fence) (q : Tally.State) :
    Tally.State :=
  let D := (TinyNative.stash Tiny.Pole.Native.table).val
  {q with main := Locker.start (CachedRing.main D g r ss)}

theorem reset_eq : reset = Joint.Firth.revive := by
  funext g r ss q
  simp only [reset, CachedRing.main_eq, Brisk.build_eq, Joint.Firth.revive, Joint.Firth.primaryCells]

/-- The final single group of rounds can use the Brisk evaluator too. -/
def finalPass (bank : Mint.Board) (U : TinyNative.Cells) (l r : ℚ)
    (ns : List ℕ) (q : Tally.State) (ws : List Lantern.Tariff) :=
  match ns with
  | [n] =>
    let w := TinyNative.tabulate (Lantern.global ws)
    Tally.finish U l r w.get (Brisk.run bank l r w.get q n)
  | _ => Conifer.run bank U l r ns q ws

theorem final_eq : finalPass = Conifer.run := by
  funext bank U l r ns q ws
  match ns with
  | [] => rfl
  | n :: m :: rest => rfl
  | [n] =>
    simp only [finalPass, Brisk.run_eq]
    rw [Conifer.run]
    rfl

@[noinline] def fast (U : TinyNative.Cells) (bank : Mint.Board) (x y a b : ℕ)
    (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  let d := Joint.plan (near (s%65536)) (walk b s)
  let v := Joint.frameOf (patch x y a b)
  let D := (TinyNative.stash Tiny.Pole.Native.table).val
  let book := Berth.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let shelf := Sail.cache D v.baseFrame book
  let start := FastMint.loop bank (TinyNative.stash Tiny.Wing.capacity).val shelf (fun _ => 0) 0
  let ws := ts.map Stamp.tariff
  let a := TinyNative.Delta.rat v.baseFrame.c.a
  let b := TinyNative.Delta.rat v.baseFrame.c.b
  let q := Brisk.run bank a b (TinyNative.tabulate (Lantern.global ws)).get start (rounds (s%65536))
  let t := tune (s%65536) q
  d.valid && (decide (0 ≤ t.u) && reaches t.u 0 t.ss && Joint.Firth.below t.u (Tally.view q).main &&
    finalPass bank U a b ns (reset v.baseFrame (First.Inland.Arch.books v) t.ss q)
      [Joint.Signed.rebate ws (Joint.Signed.factor (Tally.view q).main)])

def trial (rows : Harbor.Sheet) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  decide (y < 990000) && NativeBill.valid rows y a b n x ts &&
    fast U bank x y a b ts s ns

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

theorem fast_spec {s : ℕ} : ∃ t, fast (matrix a b).read (board (matrix a b).read) x y a b ts s ns =
    Joint.Signed.fly (patch x y a b) (near (s%65536)) (walk b s) t (ts.map Stamp.tariff) ns := by
  simp only [fast, Berth.build_eq, reset_eq, final_eq, Brisk.build_eq, Brisk.run_eq]
  let d := Joint.plan (near (s%65536)) (walk b s)
  let v := Joint.frameOf (patch x y a b)
  let D := (TinyNative.stash Tiny.Pole.Native.table).val
  let book := Sail.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let shelf := Sail.cache D v.baseFrame book
  let bank := board (matrix a b).read
  let start := FastMint.loop bank (TinyNative.stash Tiny.Wing.capacity).val shelf (fun _ => 0) 0
  let q := Conifer.apply bank shelf.left shelf.right (ts.map Stamp.tariff) start (rounds (s%65536))
  exact ⟨tune (s%65536) q,rfl⟩

theorem wholePiece (hv : ∀ q ∈ rows, Paid q)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Latitude.Dawn.Done x y a b := by
  obtain ⟨t,hf⟩ := fast_spec (x:=x) (y:=y) (a:=a) (b:=b) (ts:=ts) (s:=s) (ns:=ns)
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

end Chart.First.Inland.PlankPack
end
end N18.Interpolation.LabelLaw.Ball

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 260000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Pledge
open Pole Minted Lantern Park



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

open Shore

@[noinline] def berthStart (bank : Mint.Board) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (n : ℕ) (ws : List Lantern.Tariff) : Store :=
  let D := (TinyNative.stash Native.table).val
  let b := Berth.build D g r d.ss (tracks d.leg)
  let s := FastMint.loop bank (TinyNative.stash Wing.capacity).val
    (Sail.cache D g b) (fun _ => 0) 0
  let q := Brisk.run bank (rat g.c.a) (rat g.c.b) (TinyNative.tabulate (Lantern.global ws)).get s n
  ⟨q,Sprout.stock g (tracks d.leg) (Mint.quote bank q.bound.get).get b.aside⟩

theorem berthStart_eq : berthStart = fastStart := by
  funext bank g r d n ws
  simp only [berthStart, fastStart, Berth.build_eq]

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus

end
end N18.Interpolation.LabelLaw.Ball

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section
namespace Chart.First.Inland.SheafPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack
open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
open ParkPack (Tree fees db Off both)
set_option maxHeartbeats 620000
set_option maxRecDepth 8192

open SharePack (Stage process)

@[noinline] def planFor (P : PatchBox) (b j g : ℕ) (ws : List Lantern.Tariff) : Stage :=
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := PledgePack.mild j
  let h := Joint.frameOf P
  let s := Thunk.mk fun _ => Joint.Pledge.berthStart (board (matrix P))
    h.baseFrame (First.Inland.Arch.books h) d t.n ws
  let ok := Thunk.mk fun _ => d.valid &&
    decide (s.get.lots.length ≤ 8200 ∧ s.get.seed.main.kept.length ≤ 2100)
  ⟨d,t,s,ok⟩

theorem plan_eq : planFor = SharePack.planFor := by
  funext P b j g ws
  simp only [planFor, SharePack.planFor, Joint.Pledge.berthStart_eq]

def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let ws := fees c
  process rows P n k js (planFor P b j 0 ws) (planFor P b j g ws) x y a b c

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply SharePack.wind_okDawn hv n j k g js u
  simpa only [wind, plan_eq, SharePack.wind] using hc

end Chart.First.Inland.SheafPack
end
end N18.Interpolation.LabelLaw.Ball

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.SpanPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

/-- Reuse a common first pass only when its remaining cell lists are small. -/
@[noinline] def bounded (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := PledgePack.mild j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Pledge.berthStart v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  decide (s.lots.length ≤ 8200 ∧ s.seed.main.kept.length ≤ 2100) &&
    (d.valid && CrosswindPack.tracePath js rows P d t n k s U.read v x y a b c)

theorem bounded_eq : bounded = TrimPack.bounded := by
  funext rows x y a b n j k g js c
  simp only [bounded, TrimPack.bounded, Joint.Pledge.berthStart_eq]

def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  (TrimPack.feasible x y a b &&
    bounded rows x y a b n j k 0 (js.take 1) c) ||
  TrimPack.wind rows x y a b n j k g js c

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply DraftPack.wind_okDawn hv n j k g js u
  simpa only [wind, bounded_eq, DraftPack.wind] using hc

end Chart.First.Inland.SpanPack
end
end N18.Interpolation.LabelLaw.Ball
