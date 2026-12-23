import N18.Radial.ChartMidPitchProof
import N18.Radial.ChartMidJetJointPanel

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → Nat} {k : Nat} {P : Type}

/-- The transposed edges and leaf coefficients are shared over all input rows. -/
def radical (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  let m := ShortProduct.Joint.load (I.sweeps.get 0).source J
  let f := ShortProduct.Couplet.prepare m
  collectRows (fun x y => ShortProduct.Radical.field D I (code x) (code y) f)
    c cs t ts prepare check

theorem radical_eq (D : Board r k) (I : Input) :
    radical (P:=P) D I = joint D I := by
  funext J code c cs t ts base run
  simp only [radical,joint,ShortProduct.Radical.field_eq]

end N18.Radial.Fast.Refine.Panel
