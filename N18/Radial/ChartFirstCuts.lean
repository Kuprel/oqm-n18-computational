import N18.Radial.ChartLatitudeJetPanel

namespace N18.Radial.Fast.Refine.Cuts
open Panel

variable {r : Fin 13 → Nat} {k n : Nat} {P : Type}

/-- A downward-rounded chord at the angular subdivision j/m. -/
def chord (j m : Nat) (x y : Int) :=
  ((m : Int) * x + j * (y-x)) / m

def segment (j m : Nat) (x y : Int) :=
  if x ≤ y then chord j m x y else chord (j+1) m x y

def floorAt (j m : Nat) (f : Pair → Int) :=
  min (segment j m (f (false,false)) (f (false,true)))
    (segment j m (f (true,false)) (f (true,true)))

def merge (piece den : Nat) (X : Four (Signed r k)) : Signed r k :=
  keep fun i =>
    let Y := save4 fun e => (at4 X e).get i
    cache fun j =>
      let Z := save4 fun e => (at4 Y e).get j
      cache fun k =>
        let A := save4 fun e => (at4 Z e).get k
        save4 fun g => save2 fun a =>
          floorAt piece den fun e => (at4 (at4 A e) g).get a

def combine (piece den : Nat) (x y : PairField r k) :=
  merge piece den (save4 fun e => (if e.2 then y else x).get e.1)

/-- Keep only two consecutive tilt rows at once. Each corner belongs to
at most two adjacent intervals on either axis. -/
def walkRows (den : Nat) (row : Nat → Cache (n+1) (Signed r k)) (price : Cache n (Side × P))
    (check : Check r k P) (t : Nat) (X : Cache (n+1) (Signed r k)) : List Nat → Bool
  | [] => true
  | y::ys =>
    let Y := row y
    (List.finRange n).all (fun j =>
      let b := price.get j
      (List.range den).all fun piece =>
        check b.2 b.1 (t,y) (combine piece den (pair X j) (pair Y j))) &&
      walkRows den row price check y Y ys

@[noinline] def collectRows (den : Nat) (field : Nat → Nat → Signed r k)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  let price := cache fun j =>
    let b := neighbor c cs j
    (b,prepare b)
  let row := fun y => cache fun j => field ((c::cs).get j) y
  walkRows den row price check t (row t) ts

def batch (den : Nat) (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  collectRows den (fun x y => ShortProduct.JetCache.field D I (code x) (code y) J)
    c cs t ts prepare check

end N18.Radial.Fast.Refine.Cuts
