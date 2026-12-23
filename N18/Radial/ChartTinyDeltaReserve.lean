import N18.Radial.ChartTinyDeltaCache

namespace N18.Radial.TinyNative.Delta


namespace Reserve

/-- Initial mass paid directly, in the same units as the event ledger. -/
def relief (x : Rat) : Int := (max 0 x * (scale:Rat) * scale).floor

def search (c : Int) : List Event → Int → Int → Int → Int → Int → Int
  | [],_,d,_,_,r => if d = 0 then r else -1
  | e::es,p,d,m,b,r =>
    let h := d * (e.p-p)
    let k := m + h
    let f := b + (e.p+p)*h
    let a := max 0 (m-c)
    let y := max 0 (k-c)
    let s := charge (a*y) (b+p*h)
    let t := charge (y*y) f
    if p ≤ e.p && 0 ≤ d && 0 ≤ s && 0 ≤ t then
      search c es e.p (d+e.d) k f (max r (max s t))
    else -1

def score (c : Rat) (q : List Event) :=
  search (relief c) (q.mergeSort fun a b => a.p ≤ b.p) 0 0 0 0 1

def adjust (v : Values) (b : Block) :=
  let f := b.e.upper v
  { b with low := b.low-f, high := b.high-f }

def active (U : Cells) (a : Values) (bs : List Block) :=
  let v := contract U a
  bs.map (adjust v)

@[noinline] def charges (a : Values) (bs : List Block) (w : Values) :=
  let ts := bids bs w
  create fun i => toQ (score (entry a i) (events ts i))

def steps (U : Cells) (a : Values) (bs : List Block) : Nat → Values → Values
  | 0,w => w
  | n+1,w => steps U a bs n (nextWeights U w (charges a bs w))

def valid (U : Cells) (a : Values) (bs : List Block) (n : Nat) (z : Values) :=
  let ys := active U a bs
  let w := steps U a ys n z
  let r := charges a ys w
  every (fun i => decide (0 ≤ entry a i)) && checkBlocks ys &&
    schurTest U w (perron U w r) r

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) :=
  let ts := Quick.precompute x
  let p := Quick.chargeFor x ts
  let bs := Quick.stockFor x p ts
  x.allowed && checkCharge p && bs.all Quick.Clip.ok &&
    valid x.kernel a ((Quick.retainedClips x j bs).map Quick.Clip.decode) n z

end Reserve

end N18.Radial.TinyNative.Delta
