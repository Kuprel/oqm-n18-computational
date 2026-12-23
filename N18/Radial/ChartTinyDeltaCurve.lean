import N18.Radial.ChartTinyDeltaBand

namespace N18.Radial.TinyNative.Delta

namespace Curve

open Rank

/-- At the origin both price and cumulative cost vanish. Treat this
first interval homogeneously instead of bounding its middle control. -/
def headCost (w t c : Int) : List Event → Int → List Control × List Control
  | [],_ => ([],[])
  | e::es,d =>
    if e.p = 0 then headCost w t c es (d+e.d)
    else
      let k := d*e.p
      let f := e.p*k
      let y := max 0 (k-c)
      ([Rank.make w t y y f], Rank.ledger w t c es e.p (d+e.d) k f)

structure Data where
  stable : Statement
  start : List Control
  rest : List Control

def bundle (w d c : Rat) (es : List Event) : Data :=
  let y := Reserve.relief c
  let js := es.mergeSort fun a b => a.p ≤ b.p
  let a := (w*scale).floor
  let t := -(-d*scale).floor
  let r := headCost a t y js 0
  ⟨Rank.record w d c es,r.1,r.2⟩

def rate (l h v : Int) (e : Data) :=
  if l = 0 then
    let s := Rank.maximum 0 0 v e.start 0
    if 0 ≤ s then Rank.maximum l h v e.rest s else -1
  else Rank.maximum l h v e.stable.controls 0

def tables (bs : List Block) (w D c : Values) :=
  let ts := bids bs w
  create fun i => bundle (entry w i) (entry D i) (entry c i) (events ts i)

def marks (v : Vec) (u : Values) (es : Shelf Data) (l : Int) (s : Segment) :=
  create fun i => rate l s.high (Rank.price v u s i) (entry es i)

def passed (v : Vec) (u : Values) (es : Shelf Data) (l : Int) (s : Segment) :=
  let r := marks v u es l s
  let z := spends r
  every (fun i => decide (0 ≤ entry r i)) &&
    decide (0 ≤ s.eta ∧ z ≤ 1 ∧ 2*s.eta*(27/2000) ≤ (1-z)*toQ l)

def covers (v : Vec) (u : Values) (es : Shelf Data) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v u es l s && (decide (s.high ≤ 0) || covers v u es s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (es : Shelf Data) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).stable.valid) && covers v M.u es 0 ss

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Rat) (ss : List Segment) :=
  let r := Reserve.charges a ys w
  let M := model U w r b
  let es := tables ys w M.D a
  every (fun i => decide (0 < entry w i)) && certify U v M es ss

def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Rat) (ss : List Segment) :=
  let y := Split.late (contract U a)
  let ys := bs.map (Reserve.adjust y)
  let w := Reserve.steps U a ys n z
  checkBlocks ys && ready U v a ys w b ss

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Rat) (ss : List Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := Quick.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel x.t a ((Quick.retainedClips x j bs).map Quick.Clip.decode) n z b ss

end Curve

end N18.Radial.TinyNative.Delta
