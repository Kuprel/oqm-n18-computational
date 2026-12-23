import N18.Radial.ChartMidMeridianBill

namespace N18.Radial.TinyNative.Delta.Meridian.Coupon
open Shifted Quick Fast

structure Data where
  lines : Shelf Bill.Line
  bounds : Bounds.Table

def edge (p : Meter.Grid) (k : Key) :=
  let u := Bounds.limits (p.pos.get k)
  let v := Bounds.limits (p.neg.get k)
  Bounds.Edge.mk (min u.lo v.lo) (max u.hi v.hi)

@[noinline] def ready (p : Meter.Grid) : Data :=
  ⟨Bill.ready p,Vector.ofFn (edge p)⟩

def pair (r : Meter.Rate) (p : @& Shelf Bill.Line) (i j : Key × Int) :=
  let u := Bill.price r.x r.y r.lon p i.1
  let v := Bill.price r.x r.y r.lon p j.1
  let a := min (min (100 * Meter.unit) u) v
  let b := max (max 0 u) v
  upDiv (min (b*radix) (a*radix+(i.2*(u-a)+j.2*(v-a)))) Meter.unit

def exactFor (p : @& Data) (b : @& Meter.Bucket) :=
  match b.price.caps with
  | [i,j] => Meter.width b.cut (pair b.price p.lines i j)
  | _ => Bill.width p.lines b

def width (p : @& Data) (b : @& Meter.Bucket) :=
  let r := b.price
  match r.caps with
  | [i,j] =>
    let x := p.bounds.get i.1
    let y := p.bounds.get j.1
    let l := min x.lo y.lo
    let u := max x.hi y.hi
    let f := b.cut
    let a := min r.lon.a r.lon.b
    let h := max r.lon.a r.lon.b
    if 0 ≤ r.x ∧ r.x ≤ radix ∧ -radix ≤ a ∧ h ≤ radix then
      if 0 ≤ i.2 ∧ 0 ≤ j.2 ∧ f.rent ≤ l ∧ (f.slope ≤ 0 ∨ f.hi*f.slope ≤ l*radix) then
        max 0 (f.hi-f.lo)
      else if 0 ≤ r.y ∧ r.y ≤ radix ∧ 0 ≤ f.lo ∧
        (u < f.rent ∨ (0 < f.slope ∧ u*radix ≤ f.lo*f.slope)) then 0
      else Meter.width f (pair r p.lines i j)
    else Meter.width f (pair r p.lines i j)
  | _ => Bill.width p.lines b

def add (p : @& Data) (v : Aside.Pending) (b : Meter.Bucket) :=
  let w := width p b
  if w = 0 then v else
    Aside.Pending.mk (b.entries.foldl (Bill.post w) v.sum) (b :: v.kept)

@[noinline] def assess (bs : List Meter.Bucket) (p : Meter.Grid) :=
  bs.foldl (add (ready p)) Aside.empty

@[noinline] def step (bs : List Meter.Bucket) (p : Axis → Rat) :=
  let v := assess bs (Meter.series p)
  (tabulate fun i => Meter.decode (v.sum.get i),v.kept.reverse)

end N18.Radial.TinyNative.Delta.Meridian.Coupon
