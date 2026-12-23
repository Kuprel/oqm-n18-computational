import N18.Radial.ChartMidMeridianStrandPack
import N18.Radial.ChartMidMeridianShoreRegion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.ShorePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192


structure Section where
  stop : ℕ
  ts : List Stamp

def matrix (a b : ℕ) := Joint.priceKernel (Joint.frameOf (patch 0 0 a b))

def rounds (s : ℕ) := if s/256 = 0 then 48 else s/256

def tune (s : ℕ) : Joint.Shore.Boost :=
  let size := if (s/64)%4 = 0 then 3610 else if (s/64)%4 = 1 then 2166 else
    if (s/64)%4 = 2 then 1444 else 5776
  ⟨rounds s,fun f =>
    if f.l < (size:ℚ)/1000000 then 10 + (s/16)%4 else (top f).n⟩

def near (s : ℕ) := StrandPack.near s
def far (b s : ℕ) := StrandPack.far b s

@[noinline] def proofAt (U : TinyNative.Cells) (bank : Mint.Board) (x y a b : ℕ)
    (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  let d := Joint.plan (near s) (far b s)
  let v := Joint.frameOf (patch x y a b)
  let D := (TinyNative.stash Tiny.Pole.Native.table).val
  let book := Sail.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let shelf := Sail.cache D v.baseFrame book
  let start := FastMint.loop bank (TinyNative.stash Tiny.Wing.capacity).val shelf (fun _ => 0) 0
  let t := tune s
  d.valid && Joint.Shore.resume bank U v.baseFrame (First.Inland.Arch.books v)
    t.n d.u d.ss t.level ns start (ts.map Stamp.tariff)

def trial (rows : List FareRow) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b n : ℕ) (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  decide (y < 990000) && LanternPack.valid rows y a b n x ts &&
    proofAt U bank x y a b ts s ns

def along (rows : List FareRow) (U : TinyNative.Cells) (bank : Mint.Board)
    (y a b n s : ℕ) (ns : List ℕ) : ℕ → List Section → Bool
  | _, [] => false
  | x, u :: us => trial rows U bank x u.stop a b n u.ts s ns &&
    (if us.isEmpty then decide (u.stop = y) else along rows U bank y a b n s ns u.stop us)

def board (U : TinyNative.Cells) := Mint.board (TinyNative.stash Tiny.Pole.tariff).val U

def run (rows : List FareRow) (x y a b n s : ℕ) (ns : List ℕ) (us : List Section) :=
  let U := matrix a b
  along rows U.read (board U.read) y a b n s ns x us

variable {x y a b n s : ℕ} {ns : List ℕ} {ts : List Stamp} {rows : List FareRow}

theorem proofAt_eq : proofAt (matrix a b).read (board (matrix a b).read) x y a b ts s ns =
    Joint.Shore.fly (patch x y a b) (near s) (far b s) (tune s)
      (ts.map Stamp.tariff) ns := by rfl

theorem piece (hv : ∀ q ∈ rows, FareRow.valid q)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Area.Done x y a b := by
  simp only [trial,Bool.and_eq_true,proofAt_eq] at h
  exact Joint.Shore.region (P := patch x y a b) rfl (of_decide_eq_true h.1.1)
    h.2 (LanternPack.ready hv h.1.2)

theorem ok (hv : ∀ q ∈ rows, FareRow.valid q) (n s : ℕ) (ns : List ℕ) (us : List Section)
    (h : run rows x y a b n s ns us = true) : Area.Done x y a b := by
  unfold run at h
  induction us generalizing x with
  | nil => simp [along] at h
  | cons u us ih =>
    rw [along,Bool.and_eq_true] at h
    obtain ⟨hc,h⟩ := h
    have p : Area.Done x u.stop a b := piece hv hc
    split at h
    · rw [← of_decide_eq_true h]
      exact @p
    intro p₀ t E hp hq ht hr hu he
    exact Area.above (b := u.stop) p (ih h) hp hq ht hr hu he

end Chart.First.Inland.ShorePack
end
end N18.Interpolation.LabelLaw.Ball
