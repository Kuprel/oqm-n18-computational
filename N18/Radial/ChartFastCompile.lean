import N18.Radial.ChartFastMarket

namespace N18.Radial.Fast


namespace Raw
variable (a b : Raw)
@[inline] def toWord := Word.pack a.lo a.hi
@[inline] def merge := Raw.mk (min a.lo b.lo) (max a.hi b.hi)
@[inline] def plus := Raw.mk (a.lo+b.lo) (a.hi+b.hi)
@[inline] def divBy (d : Int) := Raw.mk (a.lo/d) (up a.hi d)
def whole :=
  let k := Word.unit
  let x := 0*a.lo
  let y := 0*a.hi
  let z := k*a.lo
  let w := k*a.hi
  Raw.mk (min (min x y) (min z w)/k) (up (max (max x y) (max z w)) k)

def bound : List Raw → Raw
  | [] => ⟨0,0⟩
  | a::p => a.plus (bound p).whole

def trim : Nat → List Raw → List Raw
  | 0,p => [bound p]
  | _+1,[] => []
  | n+1,a::p => a :: trim n p

def carry (b : Bool) : Raw → List Raw → List Raw
  | a,[] => [a]
  | a,c::p =>
    let y := c.divBy 2
    (if b then a.plus y else a) :: carry b y p

def shift (b : Bool) : List Raw → List Raw
  | [] => []
  | a::p => carry b a (shift b p)

def build : List Nat → List Raw → Raw × Tree
  | [], p =>
    let q := p.map fun a => a.divBy 1048576
    let k := bound q
    (k,.leaf k.toWord (q.map toWord))
  | n::ns,p =>
    let l := build ns (trim n (shift false p))
    let r := build ns (trim n (shift true p))
    let k := l.1.merge r.1
    (k,.node k.toWord l.2 r.2)
end Raw
end N18.Radial.Fast
