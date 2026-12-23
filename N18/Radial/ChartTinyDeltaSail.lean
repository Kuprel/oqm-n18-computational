import N18.Radial.ChartMidOutline
import N18.Radial.ChartTinyDeltaFlags

namespace N18.Radial.TinyNative.Delta

namespace Sail
open Quick

def adjust (t : Ticks.Table) (w : Values) (b : Block) :=
  let f := Ticks.upper t w b.e
  { b with low := b.low-f, high := b.high-f }

@[noinline] def trim (w : Values) (bs : List Block) := bs.map (adjust (Ticks.table w) w)

def steps (U : Cells) (a : Values) (bs : List Block) : Nat → Values → Values
  | 0,w => w
  | n+1,w => steps U a bs n
    (nextWeights U w (Cached.quotes (Cached.balances (Ticks.arrange bs w) a)))

def valid (U : Cells) (v : Vec) (a : Values) (bs : List Block) (n : Nat) (z : Values)
    (b : Rat) (ss : List Rank.Segment) :=
  let y := Split.late (contract U a)
  let ys := trim y bs
  let w := steps U a ys n z
  checkBlocks ys && Flags.ready U v a ys w b ss

def check (x : Desk) (a : Values) (j n : Nat) (z : Values) (b : Rat) (ss : List Rank.Segment) :=
  let ts := Quick.precompute x
  let p := Split.early (Quick.chargeFor x ts) (contract x.kernel a)
  let bs := Outline.stockFor x p ts
  x.allowed && every (fun i => decide (0 ≤ entry a i)) && checkCharge p &&
    bs.all Quick.Clip.ok &&
    valid x.kernel x.t a ((Quick.Incremental.retainedClips x j bs).map Quick.Clip.decode) n z b ss

end Sail
end N18.Radial.TinyNative.Delta
