import N18.Radial.ChartLatitudeScaleData

namespace N18.Radial.TinyNative.Delta.Vary
open Quick

def process (q : Rat) (x : Desk) (n m : Nat) (z : Values) :=
  let ts := Quick.precompute x
  let p := contract x.kernel (totals (ts.map fun y => part q x.nodes x.frame y.b y.l y.u))
  let bs := (ts.map fun y => kept q x.nodes x.rates x.frame p y.b y.l y.u).map Quick.pack
  x.allowed && checkCharge p &&
    (ts.all fun y => enough x.nodes x.rates x.frame p y.b y.l y.u) &&
    bs.all Clip.ok && optimize x.kernel ((Quick.retainedClips x n bs).map Clip.decode) m z

end N18.Radial.TinyNative.Delta.Vary
