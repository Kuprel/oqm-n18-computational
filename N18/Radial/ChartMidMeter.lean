import N18.Radial.ChartMidClerkSettle

namespace N18.Radial.Fast.PriceRows.Meter

open PackedCost (Terms)

structure Amount where
  major : UInt64
  minor : UInt64

def Amount.value (x : Amount) : Int :=
  (x.major.toNat : Int)*2199023255552 + x.minor.toNat

@[inline] def normalize (x : Terms) :=
  Amount.mk (x.major + x.minor / 2199023255552) (x.minor % 2199023255552)

@[inline] def larger (x y : Amount) :=
  if x.major < y.major then y else
  if y.major < x.major then x else
  if x.minor < y.minor then y else x

inductive Total where
  | small (amount : Amount)
  | wide (value : Int)

def Total.value : Total → Int
  | .small a => a.value
  | .wide z => z

@[inline] def add (x y : Amount) : Total :=
  let carry := x.minor + y.minor
  let hi := x.major + (y.major + carry / 2199023255552)
  if x.minor < 2199023255552 ∧ x.major ≤ hi then
    .small ⟨hi,carry % 2199023255552⟩
  else .wide (x.value + y.value)

/-- Keep the entire bill in two words until settlement. A failed input
test or carry bound returns to the unrestricted accumulator. -/
@[inline] def append (z : Total) (x y : Terms) (recover : Unit → Int) :=
  if x.ok && y.ok then
    let m := larger (normalize x) (normalize y)
    match z with
    | .small v => add v m
    | .wide t => .wide (t + m.value)
  else Total.wide (z.value + recover ())

end N18.Radial.Fast.PriceRows.Meter
