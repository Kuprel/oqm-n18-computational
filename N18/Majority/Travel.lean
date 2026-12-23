import N18.Majority.Spot

/-!
# Rational geometric tests

A budget bounds the distance to either endpoint on each mesh and the
change in the signed projection. Its units are millionths. Repeated
triple positions are changes of the opening angle at zero width.
-/
namespace N18.Majority
open Harmonic (M U Dir walk extended biasPair)

structure Budget where
  tilt : Nat
  spread : Nat
  turn : Nat
  chord : Nat
  bias : Nat

def Budget.check (b : Budget) (g : Spec) :=
  decide (5*315*M ≤ 200*g.south.length*b.turn ∧
    (100*b.spread)^2 + (101*b.turn)^2 ≤ (100*b.chord)^2 ∧
    100*b.chord + 15*b.spread + 102*b.tilt + 120*b.bias + 3000 ≤ 100*g.eps ∧
    1 ≤ g.eps)

def transverse (m : Model) (y : Nat) :=
  decide ((U*M)^2 ≤ (M*y)^2 + (U*m.bias)^2 + 8*U^2*M ∧
    (M*y)^2 + (U*m.bias)^2 ≤ (U*M)^2 + 8*U^2*M)

def precision (m : Model) :=
  m.arc.check false && decide (m.bias ≤ 140000 ∧ 9800000000 ≤ m.lower ∧
    m.lower ≤ m.upper ∧ m.upper ≤ U) && transverse m m.lower && transverse m m.upper

def adjoining (b : Budget) (m n : Model) :=
  biasPair m.arc n.arc && decide (n.bias ≤ m.bias+b.bias)

def inclination (p : Dir) :=
  decide (p.pt.t ≤ limit ∧ p.pt.h ≤ limit ∧
    (M*p.x)^2 + (M*p.y)^2 ≤ ((M+2:Nat)*(U:Int))^2)

def tight (b : Budget) (p q : Dir) :=
  decide (((M:Int)*(q.x-p.x))^2 + ((M:Int)*(q.y-p.y))^2 ≤ ((b.tilt:Int)*U)^2)

def Band.check (p : Band) :=
  decide (p.z ≤ 3*U ∧ p.lo ≤ p.hi ∧ p.hi ≤ limit ∧
    p.z^2 + (3*p.lo)^2 ≤ (3*U)^2 ∧ (3*U)^2 ≤ p.z^2 + (3*p.hi)^2 ∧
    p.z^2 + (3*p.hi)^2 ≤ (3*limit)^2)

/-- An endpoint can be the point of the segment nearest the origin. -/
def exterior (x y r s : Int) :=
  decide (((3:ℤ)*U)^2*((r-x)^2+(s-y)^2) ≤ (r*y-x*s)^2 ∨
    0 ≤ x*(r-x)+y*(s-y) ∨ 0 ≤ r*(x-r)+s*(y-s))

def Band.next (p q : Band) :=
  decide (p.z < q.z) && exterior p.z (3*(p.hi:Int)) q.z (3*(q.hi:Int))

def close (b : Budget) (p q : Band) :=
  let d := max p.hi q.hi - min p.lo q.lo
  decide (((q.z-p.z)^2+(3*d)^2)*M^2 ≤ (3*U*b.spread)^2)

def neighboring (b : Budget) (p q : Triple) :=
  decide (p.x ≤ q.x) &&
  (p.x == q.x || (p.roll == q.roll && p.low.next q.low && p.high.next q.high &&
    close b p.low q.low && close b p.high q.high))

def northShape (p : North) := p.b.check
def tripleShape (p : Triple) := p.low.check && p.high.check &&
  decide (p.x ≤ U ∧ p.low.z = 2*p.x ∧ p.high.z = 2*U+p.x)

def chainTest {α : Type} (f : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | x::y::xs => f x y && chainTest f (y::xs)

def geometry (b : Budget) (g : Spec) (vs : List Vertex) :=
  b.check g && walk Dir.next (extended g.tilts) &&
    (extended g.tilts).all inclination && walk (tight b) (extended g.tilts) &&
    g.ns.all northShape && chainTest (fun p q : North => p.b.next q.b) g.ns &&
    g.ts.all tripleShape && chainTest (neighboring b) g.ts &&
    vs.all (fun p => precision p.law) && chainTest (fun p q : Vertex => adjoining b p.law q.law) vs

end N18.Majority
