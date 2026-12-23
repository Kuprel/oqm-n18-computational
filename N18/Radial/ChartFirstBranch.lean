import N18.Radial.ChartFirstBandsPoint

namespace N18.Radial.Fast.Branch

/-- Hull over the unit interval, computed without a multiplication by the scale. -/
@[inline] def clip (a : Raw) := Raw.mk (min 0 (min a.lo a.hi)) (max 0 (max a.lo a.hi))

def bound : List Raw → Raw
  | [] => ⟨0,0⟩
  | a::p => a.plus (clip (bound p))

def trim : Nat → List Raw → List Raw
  | 0,p => [bound p]
  | _+1,[] => []
  | n+1,a::p => a :: trim n p

/-- The left half sends each coefficient through one exact directed division. -/
def shrink : List Raw → Int → List Raw
  | [],_ => []
  | a::p,d => a.divBy d :: shrink p (2*d)

def left : List Raw → List Raw
  | [] => []
  | a::p => a :: shrink p 2

def build : List Nat → List Raw → Raw × Tree
  | [], p =>
    let q := p.map fun a => a.divBy 1048576
    let k := bound q
    (k,.leaf k.toWord (q.map Raw.toWord))
  | n::ns,p =>
    let l := build ns (trim n (left p))
    let r := build ns (trim n (Raw.shift true p))
    let k := l.1.merge r.1
    (k,.node k.toWord l.2 r.2)

end N18.Radial.Fast.Branch
