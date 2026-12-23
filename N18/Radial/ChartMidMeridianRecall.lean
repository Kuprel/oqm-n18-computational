import N18.Radial.ChartMidMeridianCoupon

namespace N18.Radial.TinyNative.Delta.Meridian.Recall
open Shifted Quick

structure Item where
  b : Meter.Bucket
  width : Int

structure Delta where
  sum : Meter.Grid
  kept : List Item

@[inline] def payment (n : Int) (e : Meter.Pair) :=
  if n = 0 then 0 else Meter.weigh n e

@[inline] def move (v w : Int) (xs : Prices) (k : Key) (u : @& Row Meter.Pair) :=
  let row := xs.get k
  xs.set k.val (Vector.ofFn fun j =>
    let e := u.get j
    row.get j + (payment w e - payment v e)) k.isLt

def post (v w : Int) (s : Meter.Grid) (e : @& Meter.Entry) : Meter.Grid :=
  ⟨move v w s.pos e.k e.pos,move v w s.neg e.k e.neg⟩

def record (p : @& Coupon.Data) (z : Delta) (x : Item) : Delta :=
  let w := Coupon.width p x.b
  let sum := if x.width = w then z.sum
    else if x.width = 0 then x.b.entries.foldl (Bill.post w) z.sum
    else x.b.entries.foldl (post x.width w) z.sum
  if w = 0 then ⟨sum,z.kept⟩ else ⟨sum,⟨x.b,w⟩ :: z.kept⟩

@[noinline] def start (bs : List Meter.Bucket) : Delta :=
  ⟨⟨Quick.empty,Quick.empty⟩,bs.map fun b => ⟨b,0⟩⟩

@[noinline] def advance (s : Delta) (p : Meter.Grid) : Delta :=
  let y := s.kept.foldl (record (Coupon.ready p)) ⟨s.sum,[]⟩
  ⟨y.sum,y.kept.reverse⟩

@[noinline] def step (s : Delta) (p : Axis → Rat) :=
  let v := advance s (Meter.series p)
  (tabulate fun i => Meter.decode (v.sum.get i),v)

end N18.Radial.TinyNative.Delta.Meridian.Recall
