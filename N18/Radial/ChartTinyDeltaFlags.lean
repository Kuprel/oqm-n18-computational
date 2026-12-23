import N18.Radial.ChartMidShortCost
import N18.Radial.ChartMidTickPrice
import N18.Radial.ChartTinyDeltaHarbor

namespace N18.Radial.TinyNative.Delta

namespace Flags
open Rank

def feasible (cs : List Control) : Int :=
  if cs.all (fun c => decide (0 ≤ c.a)) then 0 else -1

def guide (e : Curve.Data) : Int × Int :=
  (if 0 ≤ feasible e.start then feasible e.rest else -1, feasible e.stable.controls)

@[noinline] def guides (es : Shelf Curve.Data) := create fun i => guide (entry es i)

def rate (l h v : Int) (e : Curve.Data) (g : Int × Int) :=
  if v = 0 then if l = 0 then g.1 else g.2 else Curve.rate l h v e

def raw (v : Vec) (u : Values) (es : Shelf Curve.Data) (G : Shelf (Int × Int))
    (l : Int) (s : Segment) :=
  create fun i => rate l s.high (Rank.price v u s i) (entry es i) (entry G i)

def marks (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (G : Shelf (Int × Int))
    (l : Int) (s : Segment) :=
  let z := raw v M.u es G l s
  create fun i => min (entry z i) (Bound.broad (entry w i) (entry M.D i) (entry a i)
    (entry M.u i - s.eta * tariff v true i.1))

def passed (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (G : Shelf (Int × Int)) (l : Int) (s : Segment) :=
  let r := marks v M w a es G l s
  let z := spends r
  every (fun i => decide (0 ≤ entry r i)) &&
    decide (0 ≤ s.eta ∧ z ≤ 1 ∧ 2*s.eta*(27/2000) ≤ (1-z)*toQ l)

def covers (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (G : Shelf (Int × Int)) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v M w a es G l s && (decide (s.high ≤ 0) || covers v M w a es G s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).stable.valid) && covers v M w a es (guides es) 0 ss

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Rat) (ss : List Segment) :=
  let js := Quick.Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  let M := Condensed.candidate U w r b
  let es := Cached.tables js f w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Flags.certify U v M w r es ss

def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Rat) (ss : List Segment) :=
  let y := Split.late (contract U a)
  let ys := bs.map (Reserve.adjust y)
  let w := Reserve.steps U a ys n z
  checkBlocks ys && ready U v a ys w b ss

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Rat) (ss : List Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := Harbor.stock x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel x.t a ((Quick.Incremental.retainedClips x j bs).map Quick.Clip.decode) n z b ss

end Flags
end N18.Radial.TinyNative.Delta
