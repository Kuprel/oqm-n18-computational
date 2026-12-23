import N18.Radial.ChartMidFees
import N18.Radial.ChartTinyDeltaReuse

namespace N18.Radial.TinyNative.Delta

namespace Tide
open Rank

structure Table where
  stable : Sweep.Series
  start : List Rank.Control
  rest : List Rank.Control

def convert (e : Curve.Data) : Table :=
  ⟨Sweep.prepare e.stable.controls,e.start,e.rest⟩

@[noinline] def guides (es : Shelf Curve.Data) := create fun i => convert (entry es i)

def rate (l h v : Int) (e : Table) :=
  if l = 0 then
    let s := Rank.maximum 0 0 v e.start 0
    if 0 ≤ s then Rank.maximum l h v e.rest s else -1
  else Sweep.amount l h v e.stable 0

def raw (v : Vec) (u : Values) (G : Shelf Table) (l : Int) (s : Segment) :=
  create fun i => rate l s.high (Rank.price v u s i) (entry G i)

def marks (v : Vec) (M : Model) (w a : Values) (G : Shelf Table)
    (l : Int) (s : Segment) :=
  let z := raw v M.u G l s
  create fun i => min (entry z i) (Bound.broad (entry w i) (entry M.D i) (entry a i)
    (entry M.u i - s.eta * tariff v true i.1))

def passed (v : Vec) (M : Model) (w a : Values) (G : Shelf Table) (l : Int) (s : Segment) :=
  let r := marks v M w a G l s
  let z := spends r
  every (fun i => decide (0 ≤ entry r i)) &&
    decide (0 ≤ s.eta ∧ z ≤ 1 ∧ 2*s.eta*(27/2000) ≤ (1-z)*toQ l)

def covers (v : Vec) (M : Model) (w a : Values) (G : Shelf Table) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v M w a G l s && (decide (s.high ≤ 0) || covers v M w a G s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).stable.valid) && covers v M w a (guides es) 0 ss

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Rat) (ss : List Segment) :=
  let js := Quick.Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  let M := Condensed.candidate U w r b
  let es := Reuse.tables js f w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Tide.certify U v M w r es ss

def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Rat) (ss : List Rank.Segment) :=
  let y := Split.late (contract U a)
  let ys := Sail.trim y bs
  let w := Sail.steps U a ys n z
  checkBlocks ys && Tide.ready U v a ys w b ss

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Rat) (ss : List Rank.Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.Fees.chargeFor x ts) (contract x.kernel a)
  let bs := Quick.Outline.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel x.t a ((Quick.Incremental.retainedClips x j bs).map Quick.Clip.decode) n z b ss

end Tide
end N18.Radial.TinyNative.Delta
