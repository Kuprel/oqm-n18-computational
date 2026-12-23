import N18.Radial.ChartLatitudeFluxTwins
import N18.Radial.ChartTinyDeltaCache

namespace N18.Radial.TinyNative.Delta.Shifted.Credit
open Quick

/-- Accumulate each of the six angular weights at just the occupied knots. -/
def portion (P : Vane.Pane) (q : Rat) (i : Axis) :=
  max 0 (up (q * height P i))

def payKey (P : Vane.Pane) (q : Rat) (v : Meter.Grid) (k : Key × Rat) : Meter.Grid :=
  let side := fun b => Vector.ofFn fun i : Fin 3 => portion P q (k.1,b,i)
  ⟨pay v.pos (side true) (k.1,1), pay v.neg (side false) (k.1,1)⟩

def collect (v : Meter.Grid) (P : Vane.Pane) (q : Rat) : Meter.Grid :=
  P.e.caps.foldl (payKey P q) v

def location (s : Stream.Slice) (z : Stream.Face) (a : Arc) :=
  let B := BandData.mk z.k z.g z.pos a
  capture s.h s.w Fast.Word.one (B.shift 0 (2*s.δ)) a.lon (some z.j)

def motion (s : Stream.Slice) (z : Stream.Face) (p : Position) :=
  if z.k.root = 0 ∧ z.pos = false then 0
  else if (p.raw.flip z.j).b < 0 then 0
  else s.δ + max 0 (rat (p.side.flip (!z.pos)).b)

@[noinline] def post (D : Key → Node) (s : Stream.Slice) (z : Stream.Face)
    (v : Meter.Grid) (a : Arc) : Meter.Grid :=
  let p := location s z a
  let m := motion s z p
  if m = 0 then v
  else collect v (rectangle D z.k.straight z.g p) (m / 2^s.n)

@[noinline] def compute (D : Key → Node) (s : Stream.Slice) :=
  let ts := arcRow s.n
  Stream.faces.foldl (fun v z => ts.foldl (post D s z) v) (Index.mk empty empty)

@[noinline] def cost (u : Meter.Grid) (v : Axis → Rat) : Rat :=
  TinyNative.sum fun i => max 0 (v i) * rat (u.get i)

end N18.Radial.TinyNative.Delta.Shifted.Credit
