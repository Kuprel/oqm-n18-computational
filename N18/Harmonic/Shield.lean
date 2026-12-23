import N18.Harmonic.Layout

/-!
# Comparing the small-cut prices with the true demand

On a latitude interval the two signs of the first cosine give a
quadratic and a piecewise linear lower bound. We compare on rational
subintervals, subdividing only the latitude when needed.
-/
namespace N18.Harmonic.Shield
open Tiny

structure RatPt where
  n : Int
  d : Int

def first : RatPt := ⟨0,1⟩
def last : RatPt := ⟨1,1⟩

def hits (n d : Int) :=
  if n ≤ 0 then first else if d ≤ n then last else ⟨n,d⟩

def evalAt (p : Poly) (x : RatPt) :=
  p.c*x.n^2 + p.b*x.n*x.d + p.a*x.d^2

def nonpositive (p : Poly) (x y : RatPt) :=
  decide (evalAt p x ≤ 0 ∧ evalAt p y ≤ 0 ∧
    (0 ≤ p.c ∨ p.b*x.d ≤ -2*p.c*x.n ∨ -2*p.c*y.n ≤ p.b*y.d ∨ p.b^2 ≤ 4*p.c*p.a))

structure Lines where
  c : Int
  t : Int
  top : Int
  lo : Int
  hi : Int
  useHi : Bool

def line (p : Poly) (k d e : Int) : Poly := ⟨p.a-k*d,p.b-k*e,p.c⟩

def positiveSide (p : Poly) (k : Int) (a : Lines) :=
  let v := hits (a.c-a.t) a.lo
  (v.n == 0 || nonpositive (line p k (2*a.c) 0) first v) &&
  (v.n == v.d || nonpositive (line p k (a.c+a.t) a.lo) v last)

def negativeSide (p : Poly) (k : Int) (a : Lines) :=
  let v := if a.useHi then hits (a.t-a.c) a.hi else first
  let w := hits (a.top+a.c) a.lo
  (v.n == 0 || nonpositive (line p k (a.c+a.t) (-a.hi)) first v) &&
  nonpositive (line p k (2*a.c) 0) v w &&
  (w.n == w.d || nonpositive (line p k (a.c-a.top) a.lo) w last)

def radius (z : Nat) := Nat.sqrt (U^2-z^2)

structure Frame where
  c : Nat
  t : Nat
  top : Nat
  small : Nat
  big : Nat

def normUp (d : Dir) : Nat := Nat.sqrt (d.pt.t^2+d.pt.h^2) + 1

def frame (a b : Law) (p q : Dir) : Frame :=
  let R := max (normUp p) (normUp q)
  let h := q.y.toNat*U/R
  ⟨a.c*(H/M),p.x.toNat*H/R,q.x.toNat*(H/U),
    min a.sl b.sl*h, max a.sh b.sh*p.y.toNat⟩

def lines (f : Frame) (l r : Nat) : Lines :=
  let lo := H*f.small*radius r/(U*U*r)
  let hi := H*f.big*(radius l+1)/(U*U*l) + 1
  ⟨f.c,f.t,f.top,lo,hi,decide (0 < l)⟩

def interpolate (j : Fin 13) (w : Offer) (t : Nat) : Poly :=
  let p := w j.castSucc
  let q := w j.succ
  let a := (U:Int)*(knot j.succ-t:Nat)
  let b := (U:Int)*(t-knot j.castSucc:Nat)
  ⟨a*p.a+b*q.a,a*p.b+b*q.b,a*p.c+b*q.c⟩

def polynomial (m : Bool) (p : Poly) : Poly :=
  let b := if m then p.c*10000 else 0
  ⟨(dilNum m:Int)*p.a-b,10000*p.b,2*b⟩

def opposite (p : Poly) : Poly := ⟨p.a,-p.b,p.c⟩

def endpoint (m : Bool) (j : Fin 13) (w : Offer) (a : Lines) (t : Nat) :=
  let p := polynomial m (interpolate j w t)
  let k : Int := (knot j.succ - knot j.castSucc) * t * dilNum m
  positiveSide p k a && negativeSide (opposite p) k a

def partition (m : Bool) (j : Fin 13) (w : Offer) (f : Frame) (l r : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let a := lines f l r
    if endpoint m j w a l && endpoint m j w a r then true
    else
      let mid := (l+r)/2
      decide (l < mid ∧ mid < r) &&
        partition m j w f l mid n && partition m j w f mid r n

def test (m : Bool) (w : Offer) (f : Frame) :=
  (List.finRange 13).all fun j => partition m j w f (knot j.castSucc) (knot j.succ) 25

def prices (b : ByteArray) (d : Dir) : Offer :=
  let w := readOffer b d.idx
  if d.flip then fun k => opposite (w k) else w

def square (m : Bool) (l r : Law) (v w : ByteArray) (p q : Dir) :=
  let f := frame l r p q
  test m (prices v p) f && test m (prices v q) f &&
  test m (prices w p) f && test m (prices w q) f

def protect (m : Bool) (l r : Law) (g : Grid) (v w : String) :=
  walk (square m l r v.toUTF8 w.toUTF8) (extended g.tilt)

end N18.Harmonic.Shield
