import N18.Radial.ChartFastBoard

namespace N18.Interpolation.Shells.Moment
open N18.Radial.Fast


abbrev Words (n : Nat) := Fin n → Int
abbrev Block (n m : Nat) := Fin n → Words m

@[noinline] def materialize {n m : Nat} (A : Block n m) : Block n m :=
  let rows := cache fun i => cache (A i)
  fun i j => (rows.get i).get j

namespace Pivot
variable {n : Nat}

def traceRow (A : Block (n+1) (n+1)) : Words n := fun i =>
  A 0 i.succ + A i.succ 0

def eliminate (A : Block (n+1) (n+1)) : Block n n :=
  let u := cache (traceRow A)
  let d := 4*A 0 0
  materialize fun i j =>
    A i.succ j.succ - (u.get i * u.get j) / d - (if i = j then (n:Int) else 0)

/-- Each step subtracts the rounding allowance for all remaining columns. -/
def positive : (n : Nat) → Block n n → Bool
  | 0, _ => true
  | n+1, A => decide (0 < A 0 0) && positive n (eliminate A)

/-- Add a nonnegative multiple of the unit-ball constraint. -/
def shift (A : Block (n+1) (n+1)) (bound t : Int) : Block (n+1) (n+1) :=
  fun i j =>
    let diag := if i = 0 then bound-t else t
    (if i = j then diag else 0) - A i j

def upper (A : Block (n+1) (n+1)) (bound t : Int) : Bool :=
  decide (0 ≤ t) && positive (n+1) (materialize (shift A bound t))

end Pivot

end N18.Interpolation.Shells.Moment
