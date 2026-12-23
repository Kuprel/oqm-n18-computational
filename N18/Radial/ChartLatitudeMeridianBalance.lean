import N18.Radial.ChartLatitudeMeridianDock

namespace N18.Radial.TinyNative.Delta.Meridian.Balance
open Shifted Quick

/-- A lower approximation to the subtraction, in units of the signed price. -/
def deduction (D : Key → Node) (q : Rat) (k : Key) : Int :=
  (q * (D k).m * Meter.unit).floor

structure Item where
  key : Key
  cap : Int
  offset : Int

def charge (D : Key → Node) (r : Meter.Rate) (q : Rat) :=
  r.caps.map fun k => Item.mk k.1 k.2 (deduction D q k.1)

def line (r : Meter.Rate) (p : Meter.Grid) (a : Item) :=
  (a.cap,Quick.price r.x r.y (Meter.signed r.lon p a.key) - a.offset)

def gross (r : Meter.Rate) (p : Meter.Grid) (a : List Item) :=
  Meter.billing (a.map (line r p))

def due (r : Meter.Rate) (p : Meter.Grid) (a : List Item) :=
  upDiv (gross r p a) Meter.unit

structure Ticket where
  small : List Item
  large : List Item
  gap : Rat

def ticket (D : Key → Node) (B : Band) (h : Rat) : Ticket :=
  let r := Meter.rate B.P
  ⟨charge D r ((B.a+h)*B.l),charge D r ((B.a+h)*B.r),B.a-h⟩

structure Pair where
  left : Meter.Grid
  right : Meter.Grid

def pair (p w : Axis → Rat) (l u : Rat) : Pair :=
  ⟨Meter.series (addFee p w l),Meter.series (addFee p w u)⟩

def bill (r : Meter.Rate) (a : Pair) (t : Ticket) :=
  max (due r a.left t.small) (due r a.right t.large)

def limit (lo hi : Rat) (r : Meter.Rate) (a : Pair) (t : Ticket) :=
  let v := rat (bill r a t)
  if 0 < t.gap then min hi (v/t.gap)
  else if v < t.gap*hi then lo else hi

structure Cell where
  info : Sector
  rate : Meter.Rate
  flat : Ticket
  rise : Ticket

def pack (D : Key → Node) (z : Sector) : Cell :=
  let B := z.band
  ⟨z,Meter.rate B.P,ticket D B 0,ticket D B (max 0 (min B.b (slope B)))⟩

def ceiling (a : Pair) (z : Cell) :=
  let f := limit z.info.band.low z.info.band.high z.rate a
  min (f z.flat) (f z.rise)

def add (a : Pair) (v : Meter.Grid) (z : Cell) :=
  let x := ceiling a z
  let A := z.info
  if x ≤ A.band.low then v else Meridian.collect v A.band.P (Dock.reduced A x)

@[noinline] def sumGrid (a : Pair) (zs : List Cell) :=
  let v := zs.foldl (add a) (Index.mk empty empty)
  tabulate fun i => rat (v.get i)

@[noinline] def clear (a : Pair) (zs : List Cell) :=
  zs.all fun z => decide (ceiling a z ≤ z.info.band.low)

end N18.Radial.TinyNative.Delta.Meridian.Balance
