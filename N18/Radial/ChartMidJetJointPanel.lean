import N18.Radial.ChartMidJetJoint
import N18.Radial.ChartLatitudeJetPanel

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → Nat} {k : Nat} {P : Type}

/-- The transposed edges and leaf coefficients are shared over all input rows. -/
def joint (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  let m := ShortProduct.Joint.load (I.sweeps.get 0).source J
  collectRows (fun x y => ShortProduct.Joint.field D I (code x) (code y) m)
    c cs t ts prepare check

end N18.Radial.Fast.Refine.Panel
