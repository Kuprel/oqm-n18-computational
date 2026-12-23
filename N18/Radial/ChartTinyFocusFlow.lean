import N18.Radial.ChartTinyFocusBuckets
import N18.Radial.ChartTinyFocusAll

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

namespace Meter
open Quick

structure Token where
  weight : Int
  rate : Rate

def token (D : Key → Node) (s : Stream.Slice) (z : Stream.Face) (i : Nat) : Option Token :=
  let p := z.position s i
  let k := if z.k.root = 0 ∧ z.pos = false then 0
    else if (p.raw.flip z.j).b < 0 then 0
    else s.δ + max 0 (rat (p.side.flip (!z.pos)).b)
  if k = 0 then none else
    let w := max 0 (Quick.up (k / 2^s.n))
    some ⟨w,rate (rectangle D z.k.straight z.g p)⟩

@[noinline] def tokens (D : Key → Node) (s : Stream.Slice) :=
  Stream.faces.flatMap fun z => (List.range (2^s.n)).filterMap (token D s z)

def spent (p : Grid) (w : Token) : Int :=
  w.weight * max 0 (due w.rate p)

@[noinline] def stream (ts : List Token) (v : Axis → Rat) :=
  let p := series v
  decode (ts.map (spent p)).sum

@[noinline] def flux (D : Key → Node) (s : Stream.Slice) (U : Cells) :=
  let ts := tokens D s
  tabulate fun i => stream ts (U i)

end Meter

end N18.Radial.TinyNative.Delta.Shifted
