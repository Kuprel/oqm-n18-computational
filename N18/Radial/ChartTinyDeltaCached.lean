import N18.Radial.ChartMidPeel
import N18.Radial.ChartTinyDeltaCondensed

namespace N18.Radial.TinyNative.Delta

namespace Cached

open Rank

abbrev Bookings := Shelf (List Event)

@[noinline] def arrange (ys : List Block) (w : Values) : Bookings :=
  let ts := bids ys w
  create fun i => (events ts i).mergeSort fun l r => l.p ≤ r.p

@[noinline] def balances (x : Bookings) (a : Values) :=
  create fun i => Reserve.search (Reserve.relief (entry a i)) (entry x i) 0 0 0 0 1

def quotes (f : Shelf Int) := create fun i => toQ (entry f i)

def packet (w d c : Rat) (js : List Event) (v : Int) : Curve.Data :=
  let y := Reserve.relief c
  let a := (w*scale).floor
  let t := -(-d*scale).floor
  let r := Curve.headCost a t y js 0
  ⟨⟨decide (0 < v), Rank.ledger a t y js 0 0 0 0⟩,r.1,r.2⟩

@[noinline] def tables (e : Bookings) (f : Shelf Int) (w D c : Values) :=
  create fun i => packet (entry w i) (entry D i) (entry c i) (entry e i) (entry f i)

def ready (U : Cells) (v : Vec) (a : Values) (ys : List Block) (w : Values)
    (b : Rat) (ss : List Segment) :=
  let js := arrange ys w
  let f := balances js a
  let r := quotes f
  let M := Condensed.candidate U w r b
  let es := tables js f w M.D a
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) && Bound.certify U v M w r es ss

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
    valid x.kernel x.t a ((Quick.Shared.retainedClips x j bs).map Quick.Clip.decode) n z b ss

end Cached

end N18.Radial.TinyNative.Delta
