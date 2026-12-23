import N18.Radial.ChartTinyFocusFlow
import N18.Radial.ChartTinyDeltaWind

namespace N18.Radial.TinyNative.Delta.Shifted.Meter

/-- Compute the moving-root contribution only for the primary rows. -/
@[noinline] def primaryFlux (D : Key → Node) (s : Stream.Slice) (U : Cells) : Index Rat :=
  let ts := tokens D s
  tabulate fun i => if 9 ≤ i.1.val then 0 else stream ts (U i)

structure Span where
  left : Rat
  right : Rat
  dust : Rat
  n : Nat
  floor : Rat

def quoted (D : Key → Node) (K : Index (Index Rat))
    (s : Stream.Slice) (m : Rat) : Index Rat :=
  let v := primaryFlux D s K.read
  tabulate fun i => v.get i / m

end N18.Radial.TinyNative.Delta.Shifted.Meter
