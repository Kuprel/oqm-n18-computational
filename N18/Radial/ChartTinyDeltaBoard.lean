import N18.Radial.ChartTinyDeltaQuick

namespace N18.Radial.TinyNative.Delta


namespace Quick

@[noinline] def prepare (x : Desk) (p : Values) := (x.build p).map pack

@[noinline] def keep (x : Desk) (n : Nat) (bs : List Clip) :=
  (peel x.t x.kernel n (seed x.c) bs).map Clip.decode

def check (x : Desk) (n m : Nat) (z : Values) :=
  let p := x.paid
  let bs := prepare x p
  x.allowed && checkCharge p && bs.all Clip.ok && optimize x.kernel (keep x n bs) m z

end Quick

end N18.Radial.TinyNative.Delta
