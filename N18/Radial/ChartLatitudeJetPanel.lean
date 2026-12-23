import N18.Radial.ChartFirstJetCache
import N18.Radial.ChartFirstPanelRows

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → Nat} {k : Nat} {P : Type}

/-- The field is shared by all neighboring price rectangles. -/
def quick (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  collectRows (fun x y => ShortProduct.JetCache.field D I (code x) (code y) J)
    c cs t ts prepare check

end N18.Radial.Fast.Refine.Panel
