import N18.Radial.ChartTinyDeltaStock

namespace N18.Radial.TinyNative.Delta


namespace Quick

def arcRow (n : Nat) := (List.range (2^n)).map fun j => arc n j

@[noinline] def bank : Vector (List Arc) 10 := Vector.ofFn fun n => arcRow n.val

def arcs (n : Nat) := if h : n < 10 then bank.get ⟨n,h⟩ else arcRow n

def strip (l : Corridor) : List Parcel :=
  l.spans.flatMap fun s =>
    (arcs s.n).map fun y =>
      Parcel.mk ⟨l.k,l.b,l.pos,y⟩ s.l s.u

@[noinline] def precompute (x : Desk) := x.lanes.flatMap strip

@[noinline] def chargeFor (x : Desk) (ts : List Parcel) :=
  let dropped := ts.flatMap fun y => cutLoss x.nodes x.frame y.b y.l y.u
  contract x.kernel (totals dropped)

@[noinline] def stockFor (x : Desk) (p : Values) (ts : List Parcel) :=
  let bs := ts.flatMap fun y => retain x.nodes x.rates x.frame p y.b y.l y.u
  bs.map pack

@[noinline] def retainedClips (x : Desk) (n : Nat) (bs : List Clip) :=
  runPeel x.t x.kernel n (seed x.c) bs

def speeding (x : Desk) (n m : Nat) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := stockFor x p ts
  x.allowed && checkCharge p && bs.all Clip.ok &&
    optimize x.kernel ((retainedClips x n bs).map Clip.decode) m z

end Quick

end N18.Radial.TinyNative.Delta
