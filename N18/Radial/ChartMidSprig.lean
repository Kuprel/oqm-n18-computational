import N18.Radial.ChartMidPine
import N18.Radial.ChartFirstBranch

namespace N18.Radial.Fast.Sprig

open ShortProduct

/-- The right half of the polynomial transformation reuses the same
list many times. Store the two endpoint numerators in native words
throughout that transformation, with an exact fallback on overflow. -/
inductive Row where
  | fail
  | stop
  | step (lo hi : Int64) (rest : Row)

@[inline] def down (a : Int64) := a >>> (1:UInt64).toInt64
@[inline] def upper (b : Int64) := -down (-b)

def carry (l h : Int64) : Row → Row
  | .fail => .fail
  | .stop => .step l h .stop
  | .step a b r =>
    if Bolt.light l && Bolt.light h && Bolt.light b then
      let x := down a
      let y := upper b
      .step (l+x) (h+y) (carry x y r)
    else .fail

def encode : List Raw → Row
  | [] => .stop
  | a::p =>
    let l := Int64.ofInt a.lo
    let h := Int64.ofInt a.hi
    if l.toInt = a.lo ∧ h.toInt = a.hi then carry l h (encode p)
    else .fail

def decode : Row → Option (List Raw)
  | .fail => none
  | .stop => some []
  | .step a b r =>
    match decode r with
    | none => none
    | some s => some (Raw.mk a.toInt b.toInt :: s)

def shift (p : List Raw) :=
  match decode (encode p) with
  | some q => q
  | none => Raw.shift true p

def build : List Nat → List Raw → Raw × Tree
  | [],p => Branch.build [] p
  | n::ns,p =>
    let l := build ns (Branch.trim n (Branch.left p))
    let r := build ns (Branch.trim n (shift p))
    let k := l.1.merge r.1
    (k,.node k.toWord l.2 r.2)

end N18.Radial.Fast.Sprig
