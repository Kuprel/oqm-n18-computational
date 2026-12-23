import N18.Radial.ChartMidSector

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Stations

/-- Relative locations only depend on quadrature order. All coordinates
of the table are evaluated with the original integer rounding. -/
structure Position where
  a : Int
  b : Int
  d : Nat

@[inline] def locate (p : Position) (a b : Int) :=
  (p.a*a+p.b*b)/(p.d:Int)

structure Rule (n : Nat) where
  points : Knots n Position
  mass : Cache n Int

structure Rules where
  n2 : Rule 2
  n3 : Rule 3
  n4 : Rule 4
  n5 : Rule 5
  n7 : Rule 7

def pick {n : Nat} (v : Rule n) (a b : Int) : Knots n Circle :=
  knots fun i s => circular (locate (knot v.points i s) a b)

structure Band where
  edge : Sector.Edge
  mid : Circle
  k2 : Thunk (Knots 2 Circle)
  k3 : Thunk (Knots 3 Circle)
  k4 : Thunk (Knots 4 Circle)
  k5 : Thunk (Knots 5 Circle)
  k7 : Thunk (Knots 7 Circle)

def segment (r : Rules) (a b : Int) (l m h : Circle) : Band :=
  ⟨⟨a,b,l,h⟩,m,Thunk.mk fun _ => pick r.n2 a b,
    Thunk.mk fun _ => pick r.n3 a b,Thunk.mk fun _ => pick r.n4 a b,
    Thunk.mk fun _ => pick r.n5 a b,Thunk.mk fun _ => pick r.n7 a b⟩

inductive Tree
  | leaf (a : Band)
  | pair (a : Band) (l r : Tree)

def Tree.root : Tree → Band
  | .leaf v | .pair v _ _ => v

def Tree.low : Tree → Tree
  | .leaf v => .leaf v
  | .pair _ l _ => l

def Tree.high : Tree → Tree
  | .leaf v => .leaf v
  | .pair _ _ h => h

def refine (r : Rules) : Nat → Int → Int → Circle → Circle → Tree
  | 0,a,b,x,y => .leaf (segment r a b x (circular ((a+b)/2)) y)
  | n+1,a,b,x,y =>
    let j := (a+b)/2
    let m := circular j
    .pair (segment r a b x m y) (refine r n a j x m) (refine r n j b m y)

def build (r : Rules) (n : Nat) (a b : Int) := refine r n a b (circular a) (circular b)

end Stations

end N18.Radial.MidCalc
