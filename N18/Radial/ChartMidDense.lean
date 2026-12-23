import N18.Radial.ChartMidPullback

namespace N18.Radial.MidCalc
open N18.Radial.Fast


open N18.Interpolation.Shells.Moment

/-- Store both dimensions before reading any entries. -/
abbrev Mat (n m : Nat) := Cache n (Cache m Int)

namespace Mat
variable {n m k : Nat}

@[inline] def read (A : Mat n m) : Block n m := fun i j => (A.get i).get j

@[noinline] def save (A : Block n m) : Mat n m := cache fun i => cache (A i)

def lower (A : Mat (n+1) (n+1)) : Mat n n :=
  let u := cache (Pivot.traceRow (read A))
  let d := 4*read A 0 0
  save fun i j => read A i.succ j.succ - (u.get i * u.get j)/d -
    (if i=j then (n:Int) else 0)

def positive : (n : Nat) → Mat n n → Bool
  | 0,_ => true
  | n+1,A => decide (0 < read A 0 0) && positive n (lower A)

def upper (A : Mat (n+1) (n+1)) (b t : Int) :=
  decide (0 ≤ t) && positive (n+1) (save (Pivot.shift (read A) b t))

def project (P : Ledger n) (U : Block n (k+1)) : Mat (k+1) (k+1) :=
  let V := save U
  let H := save (fun i j => sumI fun h => P.K i h * read V h j)
  let b := cache (fun j => priceUnit * sumI fun h => read V h j * P.vec.get h)
  let t := P.base*priceUnit*priceUnit
  save (fun i j => (sumI fun h => read V h i * read H h j) +
    if i = 0 then b.get j + (if j = 0 then t else 0) else 0)

def board (T : Block 8 (k+1)) : Affine :=
  let B := save T
  ⟨cache (fun i => read B i 0),
    cache (fun i => cache (fun j =>
      sumI (n:=k) (fun u => read B i u.succ * read B j u.succ)))⟩

end Mat

end N18.Radial.MidCalc
