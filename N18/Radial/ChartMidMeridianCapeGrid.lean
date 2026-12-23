import N18.Radial.ChartMidMeridianStrandPack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.CapeGrid
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192


structure Section where
  stop : ℕ
  ts : List Stamp

def matrix (a b : ℕ) := Joint.priceKernel (Joint.frameOf (patch 0 0 a b))

def cut (q : ℕ) (f : Fence) :=
  let h := if q = 0 then 50000 else if q = 1 then 7600 else if q = 2 then 2100 else 750
  if f.l < (h:ℚ)/1000000 then f else {f with n := f.n-1}

def promote (s : ℕ) (f : Fence) :=
  let p := cut ((s/4)%4) f
  let size := if s%64 < 16 then 1444 else if s%64 < 32 then 2888 else if s%64 < 48 then 722 else 1083
  if f.l < (size:ℚ)/1000000 then {p with n := 10 + (s/64)%4} else p

def near (s : ℕ) := ((legs 8).map top).map (promote s)

def far (b s : ℕ) (L : Tiny.Focus.Leg) :=
  let cap := (L.ring.span + 2*(b:ℚ)/1000000)/(1-(b:ℚ)/1000000)
  let ws := ((legs 8).map bottom).map (cut (s%4))
  InletPack.stop cap L.limit ws

@[noinline] def proofAt (U : TinyNative.Cells) (bank : Mint.Board) (x y a b : ℕ)
    (ts : List Stamp) (s : ℕ) (ns : List ℕ) :=
  let d := Joint.plan (near s) (far b s)
  let v := Joint.frameOf (patch x y a b)
  let D := (TinyNative.stash Tiny.Pole.Native.table).val
  let book := Sail.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let shelf := Sail.cache D v.baseFrame book
  let start := FastMint.loop bank (TinyNative.stash Tiny.Wing.capacity).val shelf (fun _ => 0) 0
  d.valid && Conifer.run bank U shelf.left shelf.right ns start (ts.map Stamp.tariff)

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
    Joint.Forest.fly (patch x y a b) (near s) (far b s)
      (ts.map Stamp.tariff) ns := by rfl

theorem piece (hv : ∀ q ∈ rows, FareRow.valid q)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Area.Done x y a b := by
  simp only [trial,Bool.and_eq_true,proofAt_eq] at h
  exact Joint.Forest.region (P := patch x y a b) rfl (of_decide_eq_true h.1.1)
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

end Chart.First.Inland.CapeGrid
end
end N18.Interpolation.LabelLaw.Ball
