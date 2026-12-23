import N18.Radial.ChartTinyDeltaLedger

namespace N18.Radial.TinyNative.Delta

namespace Rank

structure Segment where
  high : Int
  eta : Rat
  deriving Repr

def clip (x : Rat) := max 0 (-(-x*scale).floor)

def price (v : Vec) (u : Values) (s : Segment) (i : Axis) :=
  clip (entry u i - s.eta * tariff v true i.1)

def tables (bs : List Block) (w D c : Values) :=
  let ts := bids bs w
  create fun i => record (entry w i) (entry D i) (entry c i) (events ts i)

def marks (v : Vec) (u : Values) (es : Shelf Statement) (l : Int) (s : Segment) :=
  create fun i => maximum l s.high (price v u s i) (entry es i).controls 0

def spends (f : Shelf Int) := sum fun i => toQ (entry f i)

def passed (v : Vec) (u : Values) (es : Shelf Statement) (l : Int) (s : Segment) :=
  let r := marks v u es l s
  let z := spends r
  every (fun i => decide (0 ≤ entry r i)) &&
    decide (0 ≤ s.eta ∧ z ≤ 1 ∧ 2*s.eta*(27/2000) ≤ (1-z)*toQ l)

def covers (v : Vec) (u : Values) (es : Shelf Statement) : Int → List Segment → Bool
  | _,[] => false
  | l,s::ss =>
    passed v u es l s && (decide (s.high ≤ 0) || covers v u es s.high ss)

def certify (U : Cells) (v : Vec) (M : Model) (es : Shelf Statement) (ss : List Segment) :=
  accepts U M.D M.u (factor U M.D M.u) &&
    every (fun i => (entry es i).valid) && covers v M.u es 0 ss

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

end Rank

end N18.Radial.TinyNative.Delta
