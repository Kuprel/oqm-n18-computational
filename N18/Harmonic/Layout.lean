import N18.Harmonic.Tiny

/-!
# Integer checks on the latitude and tilt meshes and the joint weights
-/
namespace N18.Harmonic

/-- Widths of the support of a hat, in thousandths of a hemisphere. -/
def widths : Vector Nat 14 := #v[60,110,90,75,70,85,110,140,190,250,300,280,180,60]
def width (i : Ix) := widths.get i.1

def secant (x y r s : Int) :=
  decide ((U:Int)^2*((r-x)^2+(s-y)^2) ≤ (r*y-x*s)^2)

def boundCoord : Nat := 11000000000

def Lat.check (z : Lat) :=
  decide (knot z.j.castSucc ≤ z.z ∧ z.z ≤ knot z.j.succ ∧ z.z ≤ U ∧
    z.lo ≤ z.hi ∧ z.hi ≤ boundCoord ∧ z.z^2+z.lo^2 ≤ U^2 ∧ U^2 ≤ z.z^2+z.hi^2)

def Lat.next (p q : Lat) :=
  decide (p.z < q.z ∧ q.z ≤ knot p.j.succ) && secant p.z p.hi q.z q.hi

def staircase (prev : Nat) (p : Lat) : List Lat → Bool
  | [] => decide (p.z = U ∧ p.w + prev = U)
  | q :: qs => p.next q && decide (p.w + prev = q.z) && staircase p.z q qs

def latitudes (xs : List Lat) :=
  xs.all Lat.check && match xs with
  | [] => false
  | p :: ps => decide (p.z = 0) && staircase 0 p ps

def massAtKnot (k : K) (z : Lat) : Int :=
  (Tiny.L / (z.span:Int)) * z.w *
    ((if k = z.j.castSucc then (z.left:Int) else 0) +
     (if k = z.j.succ then (z.right:Int) else 0))

def masses (xs : List Lat) :=
  (List.finRange 14).all fun k =>
    (xs.map (massAtKnot k)).sum == Tiny.L * 10000000 * widths.get k

structure Dir where
  pt : Tilt
  idx : Nat
  negT : Bool
  negH : Bool
deriving Inhabited

def Dir.x (d : Dir) : Int := if d.negT then -(d.pt.t:Int) else d.pt.t
def Dir.y (d : Dir) : Int := if d.negH then -(d.pt.h:Int) else d.pt.h
def Dir.flip (d : Dir) := d.negT != d.negH

def extended (xs : List Tilt) : List Dir :=
  let ds := xs.zipIdx.map (fun t => (⟨t.1,t.2,false,false⟩ : Dir))
  match ds with
  | [] => []
  | p :: ps => {p with negT := true} :: (p :: ps) ++ [{(p::ps).getLast! with negH := true}]

def Dir.check (p : Dir) :=
  decide (0 < p.pt.t ∧ 0 < p.pt.h ∧ p.pt.t ≤ boundCoord ∧ p.pt.h ≤ boundCoord)

def Dir.next (p q : Dir) :=
  decide (p.x ≤ q.x ∧ q.y ≤ p.y ∧ (p.x < q.x ∨ q.y < p.y) ∧ 0 < q.x ∧ 0 < p.y ∧
    (0 < p.x ∨ 0 < q.y)) &&
    secant p.x p.y q.x q.y

def steps (f : Dir → Dir → Bool) (p : Dir) : List Dir → Bool
  | [] => decide (p.y ≤ 0 ∧ 0 < p.x)
  | q :: qs => f p q && steps f q qs

def walk (f : Dir → Dir → Bool) (xs : List Dir) :=
  match xs with
  | [] => false
  | p :: ps => decide (p.x ≤ 0 ∧ 0 < p.y) && steps f p ps

def layout (g : Grid) :=
  latitudes g.lat && masses g.lat &&
  decide (0 < g.lon.length ∧ g.lon.length < 2^64) &&
  (g.lon.map Tiny.Y).sum == 0 &&
  (extended g.tilt).all Dir.check && walk Dir.next (extended g.tilt)

def matMass (l : Law) (s : Bool) : Nat :=
  (indices.map fun i => (indices.map fun j => l.mat s i j * width i * width j).sum).sum

def dilNum (m : Bool) : Nat := if m then 10001 else 10000

def Law.check (m : Bool) (l : Law) :=
  decide (l.c ≤ M ∧ l.sl ≤ l.sh ∧ l.sh ≤ boundCoord ∧ l.dil = dilNum m ∧
    (l.sl*M)^2 + (l.c*U)^2 ≤ (U*M)^2 ∧
    (matMass l false + matMass l true)*M + (U*8000^2)*l.eps = (U*8000^2)*M) &&
  indices.all (fun i => reserve i != 0 ||
    indices.all (fun j => l.mat false i j == 0 && l.mat true i j == 0))

def tangent (k : Nat) (l : Law) :=
  decide (((M:Int)*l.sh)^2 * (4*(M:Int)^2-(k:Int)^2) ≥
    (U:Int)^2 * (2*(M:Int)^2-(l.c:Int)*k)^2)

def biasPair (l r : Law) :=
  decide (l.c < r.c) && tangent (l.c+r.c) l && tangent (l.c+r.c) r

end N18.Harmonic
