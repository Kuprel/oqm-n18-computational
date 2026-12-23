import N18.Radial.ChartMidStream

namespace N18.Radial.Fast.ShortProduct.Couplet

/-- Two Horner accumulators consume one chain of coefficient pairs. -/
inductive Chain where
  | stop
  | step (a b c d : Int64) (tail : Chain)

def encode : List Word → List Word → Option Chain
  | [],[] => some .stop
  | x::xs,y::ys =>
    if Bolt.usable x && Bolt.usable y then
      (encode xs ys).map (Chain.step x.lo x.hi y.lo y.hi)
    else none
  | _,_ => none

def pad (n : Nat) (xs : List Word) := List.replicate (n-xs.length) Word.zero ++ xs

def pack (xs ys : List Word) := encode (pad ys.length xs) (pad xs.length ys)

/-- The state, coefficients and all four products remain machine integers. -/
def loop (u v a b c d : Int64) (q : @& Chain) : Option (Word × Word) :=
  match q with
  | .stop => some (⟨a,b,none⟩,⟨c,d,none⟩)
  | .step m n r s p =>
    if Compact.acceptable a b && Compact.acceptable c d then
      let z := (0:UInt64).toInt64
      let aa := Lanes.floor (if z ≤ a then u else v) a
      let bb := -Lanes.floor (if b ≤ z then -u else -v) b
      let cc := Lanes.floor (if z ≤ c then u else v) c
      let dd := -Lanes.floor (if d ≤ z then -u else -v) d
      if (Bolt.light aa && Bolt.light bb) && (Bolt.light cc && Bolt.light dd) then
        loop u v (m+aa) (n+bb) (r+cc) (s+dd) p
      else none
    else none

def run (p : @& Chain) (x : @& Word) :=
  let z := (0:UInt64).toInt64
  loop x.lo x.hi z z z z p

end N18.Radial.Fast.ShortProduct.Couplet
