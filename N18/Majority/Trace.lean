import N18.Majority.Data
/-!
# Computing the three transfers

The proposed amounts are a search heuristic within the check. The final
clamps enforce the support conditions independently of the heuristic.
All angles for a given triple use the same rotation of a full circle.
-/
namespace N18.Majority
open Harmonic Harmonic.Fast

def light (m : Model) (t : Tilt) (b : Band) : Beam :=
  let slope (y s : Nat) := (t.h*y*s*H/(U*U*U))*100004/100000
  ⟨t.t*b.z*H/(3*U*U), slope b.hi m.upper, slope b.lo m.lower, b.z*m.bias*H/(3*U*M)⟩

structure Reply where
  cost : Word
  plus : Bool
deriving Inhabited

@[inline] def answer (b : Beam) (p : Point) : Reply :=
  let a := b.a.toUInt64
  let top := times b.b.toUInt64 p.x
  let f := if p.neg then cut a (times b.c.toUInt64 p.x) else a+top
  let g := if p.neg then cut top a else 0
  ⟨cut (max f g+128) b.l.toUInt64, decide (g ≤ f)⟩

structure Move where
  i : Word
  j : Word
  k : Word
deriving Inhabited

@[inline] def Move.sum (v : Move) := v.i+v.j+v.k
@[inline] def Move.scale (v : Move) (s : Word) : Move :=
  ⟨v.i*s/10000000,v.j*s/10000000,v.k*s/10000000⟩

@[inline] def portion (h d e : Word) (p : Reply) : Word :=
  min (h*500000) (cut p.cost e*h/d)

@[inline] def take (p q : Reply) (v x y : Word) : Word :=
  if p.plus == q.plus then min v (min x y) else 0

@[inline] def want (h a b z : Word) : Word :=
  if z ≥ h then 0
  else if h-z ≥ a+b then 10000000
  else (h-z)*10000000/(a+b)

def suggest (m : Model) (c : Caps) (e : Word) (a b d : Reply) : Move :=
  let h := c.height.toUInt64
  let u := m.slope.toUInt64
  let t := h*1000000
  let x := portion h u e a
  let y := portion h u e b
  let z := portion h u e d
  let r := cut c.left.toUInt64 a.cost
  let s := cut c.left.toUInt64 b.cost
  let w := cut c.right.toUInt64 d.cost
  let v : Move := ⟨take b d r y z, take d a s z x, take a b w x y⟩
  let f := if v.sum > t then v.scale (10000000*t/v.sum) else v
  let k := max (want t f.j f.k r) (max (want t f.k f.i s) (want t f.i f.j w))
  f.scale (10000000 - (10000000-k)*m.taper.toUInt64/1000000)

@[inline] def limitMove (eps : Nat) (a b : Reply) (t : Word) : Nat :=
  if a.plus = b.plus then
    min t.toNat ((min a.cost.toNat b.cost.toNat - eps)/2)
  else 0

structure Trace where
  a : Nat
  b : Nat
  c : Nat
  i : Nat
  j : Nat
  k : Nat
deriving Inhabited

def Trace.mirror (u : Trace) : Trace := ⟨u.b,u.a,u.c,u.j,u.i,u.k⟩
def Trace.total (u : Trace) := u.i+u.j+u.k

def moveAt (m : Model) (c : Caps) (e : Nat) (a b d : Reply) : Trace :=
  let u := suggest m c e.toUInt64 a b d
  let i := limitMove e b d u.i
  let j := limitMove e d a u.j
  let k := limitMove e a b u.k
  ⟨a.cost.toNat-j-k,b.cost.toNat-k-i,d.cost.toNat-i-j,i,j,k⟩

def halfIndex (n j : Nat) : Nat := if j < n then j else 2*n-1-j
def forward (n r j : Nat) := (j+r)%(2*n)
def back (n r j : Nat) := (j+2*n-r)%(2*n)

def GridTrace (m : Model) (c : Caps) (eps : Nat) (z : Triple)
    (t : Tilt) (xs : Array Node) : Array Trace :=
  let n := xs.size
  let l := light m t z.low
  let h := light m t z.high
  let v := xs.map fun x => answer l x.pt
  (Array.range n).map fun j =>
    moveAt m c eps (v.getD (halfIndex n (back n z.roll j)) default)
      (v.getD (halfIndex n (forward n z.roll j)) default) (answer h (xs.getD j default).pt)

def atIndex (a : Array Trace) (j : Nat) :=
  if j < a.size then a.getD j default else (a.getD (2*a.size-1-j) default).mirror

def northRow (m : Model) (t : Tilt) (xs : List Node) (z : North) : Row :=
  let b := light m t z.b
  ⟨z.h,xs.map fun p => ⟨p,(answer b p.pt).cost.toNat+2*(b.l+1)⟩⟩

def chargeRow (h : Hat) (a : Array Node) (l : Nat) (f : Nat → Nat) : Row :=
  ⟨h,(List.range l).map fun i => ⟨a.getD (halfIndex a.size i) default, f i⟩⟩

def five (m : Model) (c : Caps) (eps : Nat) (t : Tilt) (xs : Array Node)
    (z : Triple) : List Row :=
  let n := xs.size
  let v := GridTrace m c eps z t xs
  let f := fun i => atIndex v (forward n z.roll i)
  let b := fun i => atIndex v (back n z.roll i)
  [chargeRow z.h₁ xs n (fun i => ((f i).a+(b i).b+1)/2),
   chargeRow z.h₂ xs n (fun i => (atIndex v i).c),
   chargeRow z.h₃ xs n (fun i => (atIndex v i).total),
   chargeRow z.h₄ xs (2*n) (fun i => (b i).i),
   chargeRow z.h₅ xs n (fun i => (atIndex v i).k)]

end N18.Majority
