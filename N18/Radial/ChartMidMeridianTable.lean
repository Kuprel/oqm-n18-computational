import N18.Radial.ChartMidMeridianAside
import N18.Radial.ChartMidOutline

namespace N18.Radial.TinyNative.Delta.Meridian.Table
open Shifted Quick N18.Radial.Fast

def ceilPair (x y : Rat) :=
  upDiv (x.num * y.num * radix) ((x.den*y.den : Nat):Int)

def ceilTriple (x y z : Rat) :=
  upDiv (max 0 (x.num*y.num) * z.num * radix) ((x.den*y.den*z.den : Nat):Int)

def row (x angle : Rat) (a b : Row Rat) :=
  Vector.ofFn fun j : Fin 3 =>
    Meter.Pair.mk (max 0 (ceilTriple x (a.get j) angle))
      (max 0 (ceilPair (max 0 x) (b.get j)))

def datum (A : MeanPanel) (a : Row Rat) (l u : Rat) (k : Key) :=
  let v := Envelope.height A.pane.e.caps k
  Meter.Entry.mk k (row (v*l) A.angle a A.full) (row (v*u) A.angle a A.full)

def rate (P : Vane.Pane) : Meter.Rate :=
  ⟨Ticks.scaled P.e.weights.low,Ticks.scaled P.e.weights.high,P.y,
    P.e.caps.map fun k => (k.1,-Ticks.scaled (-k.2))⟩

def fee (c : Shifted.Charge) (u : Rat) : Meter.Fee :=
  ⟨Ticks.scaled c.start,-Ticks.scaled (-u),Ticks.scaled c.floor,Ticks.scaled c.slope⟩

@[noinline] def fill (A : MeanPanel) : Meter.Bucket :=
  let c := datum A (Vector.ofFn (shape A.pane.e.weights))
    (side A.pane.y true) (side A.pane.y false)
  ⟨rate A.pane,fee A.cost A.u,A.pane.e.caps.map (fun k => c k.1)⟩

end N18.Radial.TinyNative.Delta.Meridian.Table
