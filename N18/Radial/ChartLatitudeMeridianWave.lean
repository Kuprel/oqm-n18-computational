import N18.Radial.ChartLatitudeMeridianSky
import N18.Radial.ChartMidMeridianCaravan

namespace N18.Radial.TinyNative.Delta.Meridian.Wave
open Shifted Quick

structure Pay where
  left : Shelf Bill.Line
  right : Shelf Bill.Line

def ready (a : Balance.Pair) : Pay := ⟨Bill.ready a.left,Bill.ready a.right⟩

@[inline] def due (r : Meter.Rate) (p : @& Shelf Bill.Line) (xs : List Balance.Item) :=
  let v := xs.map fun x => (x.cap,Bill.price r.x r.y r.lon p x.key - x.offset)
  upDiv (Meter.billing v) Meter.unit

def limit (b : Band) (r : Meter.Rate) (a : Pay) (t : Balance.Ticket) :=
  let v := rat (max (due r a.left t.small) (due r a.right t.large))
  if 0 < t.gap then min b.high (v/t.gap)
  else if v < t.gap*b.high then b.low else b.high

def ceiling (a : Pay) (z : Balance.Cell) :=
  let f := limit z.info.band z.rate a
  min (f z.flat) (f z.rise)

def credit (p : Vane.Pane) (q : Row Rat) (v : Meter.Grid) (k : Key × Rat) : Meter.Grid :=
  let h := Envelope.height p.e.caps k.1
  let side := fun b =>
    let c := max 0 (h * Shifted.side p.y b)
    Vector.ofFn fun j : Fin 3 => max 0 (Table.ceilPair c (q.get j))
  ⟨pay v.pos (side true) (k.1,1),pay v.neg (side false) (k.1,1)⟩

def post (v : Meter.Grid) (t : Balance.Cell × Rat) : Meter.Grid :=
  let A := t.1.info
  let P := A.band.P
  P.e.caps.foldl (credit P (Dock.reduced A t.2)) v

@[noinline] def step (pair : Balance.Pair) (zs : List Balance.Cell) :=
  let a := ready pair
  let xs := zs.filterMap fun z =>
    let t := (z,ceiling a z)
    if Front.active t then some t else none
  let v := xs.foldl post (Index.mk empty empty)
  (tabulate fun i => rat (v.get i), xs.map Prod.fst)

end N18.Radial.TinyNative.Delta.Meridian.Wave
