import N18.Radial.ChartTinyFocusData

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

structure Charge where
  slope : Rat
  floor : Rat
  start : Rat

def charge (B : Cell) (g : Base) (r : Rates) (P : Position) : Charge :=
  let q := den g B.a
  let a := B.rate g r P
  let d := rat (B.shift g P).a
  let t := if 0 < d then max 0 (min (rat a.a) (B.opposite g r P)) else 0
  ⟨rat (q.prod a).a, 2*d*t, max B.p.l (d / rat q.b)⟩

def Charge.upper (c : Charge) (u p : Rat) :=
  if p < c.floor then 0 else if 0 < c.slope then min u (p / c.slope) else u

def Charge.mass (c : Charge) (u p : Rat) := max 0 (c.upper u p - c.start)

end N18.Radial.TinyNative.Delta.Shifted
