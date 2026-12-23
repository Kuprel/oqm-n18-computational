import N18.Radial.ChartMidMeridianRecallLoop

namespace N18.Radial.TinyNative.Delta.Meridian.Gate
open Shifted Quick

abbrev Stamp := List (Key × Int)

def prepare (b : Band) (t : Balance.Ticket) : Option Stamp :=
  let v := Quick.up (t.gap * b.high)
  let h := v*(2*cube)
  if h ≤ 100*Meter.unit ∧ t.small.isEmpty = false ∧ t.small.all (fun i => decide (0 ≤ i.cap)) then
    some (t.small.map (fun i => (i.key,upDiv (h+i.offset) (2*cube))))
  else none

def reserve (z : Balance.Cell) : Option Stamp :=
  let r := z.rate
  if 0 ≤ r.x ∧ r.x ≤ radix ∧ -radix ≤ min r.lon.a r.lon.b ∧
      max r.lon.a r.lon.b ≤ radix then
    match prepare z.info.band z.flat, prepare z.info.band z.rise with
    | some l, some u => some (l ++ u)
    | _,_ => none
  else none

structure Cost where
  full : Wave.Pay
  bound : Bounds.Table

@[noinline] def ready (a : Balance.Pair) : Cost :=
  ⟨Wave.ready a,Vector.ofFn (Coupon.edge a.left)⟩

def good (a : Cost) (s : Stamp) := s.all fun i => decide (i.2 ≤ (a.bound.get i.1).lo)

def permit (a : Cost) (s : Option Stamp) : Bool :=
  match s with
  | none => false
  | some t => good a t

def ceiling (a : Cost) (z : Balance.Cell) (s : Option Stamp) :=
  if permit a s then z.info.band.high else Wave.ceiling a.full z

end N18.Radial.TinyNative.Delta.Meridian.Gate
