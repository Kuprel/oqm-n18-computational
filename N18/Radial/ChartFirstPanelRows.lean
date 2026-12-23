import N18.Radial.ChartFirstBoltField
import N18.Radial.ChartFirstAnisoCache

namespace N18.Radial.Fast.Refine.Panel

abbrev Side := Nat × Nat

variable {r : Fin 13 → Nat} {k n : Nat} {P : Type}

def neighbor (c : Nat) (cs : List Nat) (j : Fin cs.length) : Side :=
  ((c::cs).get j.castSucc,(c::cs).get j.succ)

def pair (X : Cache (n+1) (Signed r k)) (j : Fin n) : PairField r k :=
  ⟨X.get j.succ,X.get j.castSucc⟩

abbrev Check (r : Fin 13 → Nat) (k : Nat) (P : Type) :=
  P → Side → Side → Signed r k → Bool

/-- Keep only two consecutive tilt rows at once. Each corner belongs to
at most two adjacent intervals on either axis. -/
def walkRows (row : Nat → Cache (n+1) (Signed r k)) (price : Cache n (Side × P))
    (check : Check r k P) (t : Nat) (X : Cache (n+1) (Signed r k)) : List Nat → Bool
  | [] => true
  | y::ys =>
    let Y := row y
    (List.finRange n).all (fun j =>
      let b := price.get j
      check b.2 b.1 (t,y) (merge (pair X j) (pair Y j))) &&
      walkRows row price check y Y ys

@[noinline] def collectRows (field : Nat → Nat → Signed r k)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  let price := cache fun j =>
    let b := neighbor c cs j
    (b,prepare b)
  let row := fun y => cache fun j => field ((c::cs).get j) y
  walkRows row price check t (row t) ts

def batch (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  collectRows (fun x y => ShortProduct.Bolt.field D I (code x) (code y) J)
    c cs t ts prepare check

end N18.Radial.Fast.Refine.Panel
