import N18.Radial.ChartMidMeridianSpan

namespace N18.Radial.TinyNative.Delta.Meridian.Basis
open Shifted Quick Fast

def shape (x y : Int) (j : Fin 3) :=
  if j = 0 then 2*(radix-x)*(radix-x)
  else if j = 1 then min (radix*radix) (4*y*(radix-x))
  else 2*y*y

def side (z : Word) (b : Bool) := if b then radix+z.b else radix-z.a

def full (r : Factor) (a : Arc) (d : Word) (j : Fin 3) :=
  max 0 (((factorCost r a j).prod Word.one).prod d).b

def row (v : Rat) (l n : Int) (s m : Row Int) : Row Meter.Pair :=
  let t := v.num*l
  let h := (v.den:Int)*4*radix*radix*n
  let u := (v.den:Int)*radix
  Vector.ofFn fun j : Fin 3 =>
    ⟨max 0 (upDiv (t*s.get j) h),max 0 (upDiv (t*m.get j) u)⟩

def entry (cs : List (Key × Rat)) (l u n : Int) (s m : Row Int) (i : Key × Rat) :=
  let v := Envelope.height cs i.1
  Meter.Entry.mk i.1 (row v l n s m) (row v u n s m)

@[noinline] def fill (cs : List (Key × Rat)) (t z : Word) (c : Meter.Fee)
    (n : Int) (m : Row Int) : Meter.Bucket :=
  let q := Meter.Rate.mk t.a t.b z (cs.map fun k => (k.1,-Ticks.scaled (-k.2)))
  let s := Vector.ofFn (shape t.a t.b)
  ⟨q,c,cs.map (entry cs (side z true) (side z false) n s m)⟩

end N18.Radial.TinyNative.Delta.Meridian.Basis
