import N18.Radial.ChartLatitudeFluxQuote

namespace N18.Radial.TinyNative.Delta.Shifted.Meter

abbrev Kernel := Index (Index Rat)

def Span.passed (q : Span) : Bool :=
  decide (0 < q.floor ∧ 0 < q.dust ∧ q.dust ≤ 1/10 ∧
    q.floor^2 ≤ 1-q.left^2 ∧ q.floor^2 ≤ 1-q.right^2)

def Span.slice (q : Span) : Stream.Slice :=
  let h := Cap.envelope q.left q.right
  ⟨h,h.normal,q.dust,q.n⟩

def chargesFor (ts : List Token) (U : Kernel) (m : Rat) : Index Rat :=
  tabulate fun i =>
    if 9 ≤ i.1.val then 0 else
      let v := U.get i
      stream ts v.get / m

/-- Endpoint prices share the geometry of every moving crossing. -/
@[noinline] def twins (D : Key → Node) (q : Span) (U V : Kernel) :=
  let ts := tokens D q.slice
  (chargesFor ts U q.floor, chargesFor ts V q.floor)

def location (i : Axis) :=
  6 * i.1.val + (if i.2.1 then 0 else 3) + i.2.2.val

def lookup (a : Array Nat) (i : Axis) : Rat :=
  (a[location i]?.getD 0 : Nat) / (1000000000 : Rat)

structure Slip where
  span : Span
  low : Array Nat
  high : Array Nat

def below (v : Index Rat) (a : Array Nat) :=
  Current.axes.all fun i => decide (v.get i ≤ lookup a i)

def Slip.check (D : Key → Node) (U V : Kernel) (w : Slip) :=
  w.span.passed && (let z := twins D w.span U V
    below z.1 w.low && below z.2 w.high)

end N18.Radial.TinyNative.Delta.Shifted.Meter
