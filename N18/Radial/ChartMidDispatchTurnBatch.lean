import N18.Radial.ChartMidDispatchTurnProof

namespace N18.Radial.Fast.Refine.Turn

open Panel
variable {r : Fin 13 → ℕ} {k n : ℕ} {P : Type}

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
  let m := ShortProduct.Joint.load (I.sweeps.get 0).source J
  let f := ShortProduct.Rack.prepare (ShortProduct.Couplet.prepare m)
  collectRows den (fun x y => ShortProduct.ShortLaurel.field D I (code x) (code y) f)
    c cs t ts prepare check

theorem walkRows_eq (den : ℕ) (row : ℕ → Cache (n+1) (Signed r k))
    (price : Cache n (Side × P)) (check : Check r k P)
    (t : ℕ) (X : Cache (n+1) (Signed r k)) (ts : List ℕ) :
    walkRows den row price check t X ts = Cuts.walkRows den row price check t X ts := by
  induction ts generalizing t X with
  | nil => rfl
  | cons y ys ih =>
    simp only [walkRows,Cuts.walkRows,combine_eq,ih]

theorem batch_eq (den : ℕ) (D : Board r k) (I : Input) (J : Edges.Store) (code : ℕ → Word)
    (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : Check r k P)
    (h : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source) :
    batch den D I J code c cs t ts prepare check = Cuts.batch den D I J code c cs t ts prepare check := by
  simp only [batch,Cuts.batch,collectRows,Cuts.collectRows,walkRows_eq,
    ShortProduct.ShortLaurel.field_eq,ShortProduct.Laurel.field_eq,
    ShortProduct.Trunk.field_eq,ShortProduct.Radical.field_eq,ShortProduct.Joint.field_eq _ _ _ _ _ h]

end N18.Radial.Fast.Refine.Turn
