import N18.Radial.ChartTinyDeltaCurve

namespace N18.Radial.TinyNative.Delta

namespace Bound

open Rank

def broad (w d r v : Rat) :=
  let x := w/r-d
  if 0 < x then Rank.clip ((max 0 v)^2/x) else -1

def marks (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data)
    (l : Int) (s : Segment) :=
  let z := Curve.marks v M.u es l s
  create fun i => min (entry z i) (broad (entry w i) (entry M.D i) (entry a i)
    (entry M.u i - s.eta * tariff v true i.1))

def passed (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (l : Int) (s : Segment) :=
  let r := marks v M w a es l s
  let z := spends r
  every (fun i => decide (0 ≤ entry r i)) &&
    decide (0 ≤ s.eta ∧ z ≤ 1 ∧ 2*s.eta*(27/2000) ≤ (1-z)*toQ l)

def covers (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v M w a es l s && (decide (s.high ≤ 0) || covers v M w a es s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (w a : Values) (es : Shelf Curve.Data) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).stable.valid) && covers v M w a es 0 ss

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Rat) (ss : List Segment) :=
  let r := Reserve.charges a ys w
  let M := model U w r b
  let es := Curve.tables ys w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && certify U v M w r es ss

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

end Bound

end N18.Radial.TinyNative.Delta
