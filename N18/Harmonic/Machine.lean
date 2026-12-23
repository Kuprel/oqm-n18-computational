/-!
# Finite arithmetic for the angular offers

This file contains executable Lean definitions only. The integer computations
use no external functions. All indices of the tables are bounded. The proof
of the analytic inequalities from acceptance is separate.
-/
namespace N18.Harmonic

abbrev K := Fin 14
abbrev SignPair := Bool × Bool
abbrev Ix := K × SignPair
abbrev W := UInt64

def U : Nat := 10000000000
def H : Nat := 1000000000000
def V : Nat := 1000000000000000
def M : Nat := 1000000
def Q : Nat := 275

def knots : Vector Nat 14 :=
  #v[0,60,110,150,185,220,270,330,410,520,660,820,940,1000]
def reserves : Vector Nat 14 :=
  #v[0,96,176,240,296,304,304,304,304,304,304,304,304,304]

def knot (i : K) := (knots.get i) * 10000000
def reserve (i : Ix) := reserves.get i.1

structure Ray where
  /-- The stored angular coordinates are U(1+x) and U(1+y). -/
  x : Nat
  y : Nat
deriving Inhabited

structure Tilt where
  t : Nat
  h : Nat
deriving Inhabited

structure Lat where
  j : Fin 13
  z : Nat
  hi : Nat
  lo : Nat
  /-- Twice the trapezoid weight, in units of 1/U. -/
  w : Nat
deriving Inhabited

def Lat.left (r : Lat) := knot r.j.succ - r.z
def Lat.right (r : Lat) := r.z - knot r.j.castSucc
def Lat.span (r : Lat) := knot r.j.succ - knot r.j.castSucc

structure Grid where
  lat : List Lat
  lon : List Ray
  tilt : List Tilt

structure Law where
  c : Nat
  eps : Nat
  sl : Nat
  sh : Nat
  /-- 10000 for the first harmonic and 10001 for the first two. -/
  dil : Nat
  /-- Northern or southern partner, then knot, then knot. -/
  plus : Bool → K → K → Nat
  minus : Bool → K → K → Nat
  extra : Bool → K → K → Nat

def Law.mat (f : Law) (s : Bool) (i j : Ix) : Nat :=
  (if i.2.1 = j.2.1 then f.plus s i.1 j.1 else f.minus s i.1 j.1) +
  (if i.2.2 = j.2.2 then 0 else f.extra s i.1 j.1)

/-- Projection data on a single latitude. -/
structure Beam where
  a : Nat
  b : Nat
  c : Nat
  l : Nat
deriving Inhabited

def beam (f : Law) (u : Tilt) (r : Lat) : Beam :=
  ⟨r.z*u.t*H/(U*U),
   r.hi*u.h*f.sh*f.dil*H/(U*U*U*10000),
   r.lo*u.h*f.sl*f.dil*H/(U*U*U*10000),
   r.z*f.c*H/(U*M)⟩

namespace Fast

abbrev m : W := 1000000
abbrev d : W := 1000000000000

/-- Multiply in two base-million digits. -/
@[inline] def times (a b : W) : W :=
  (a*(b/m) + a/m*(b%m) + (a%m)*(b%m)/m) / m

@[inline] def ratio (a b : W) : W :=
  ((a*m)/b)*m + (a*m%b)*m/b

structure Four where
  a : W
  b : W
  c : W
  d : W
deriving Inhabited

def Four.zero : Four := ⟨0,0,0,0⟩

@[inline] def Four.get (r : Four) (i : SignPair) : W :=
  if i.2 then (if i.1 then r.d else r.c) else (if i.1 then r.b else r.a)
@[inline] def four (f : SignPair → W) : Four :=
  ⟨f (false,false), f (true,false), f (false,true), f (true,true)⟩

@[inline] def Four.eval (f v : Four) : W :=
  times f.a v.a + times f.b v.b + times f.c v.c + times f.d v.d

@[inline] def Four.add (a b : Four) (v : W) : Four :=
  four (fun i => a.get i + times v (b.get i))

structure Point where
  x : W
  neg : Bool
  f : Four
deriving Inhabited

def coord (v : Nat) (s : Bool) : Nat := if s then 2*U-v else v
def point (r : Ray) : Point :=
  ⟨((r.x-U + (U-r.x))*100).toUInt64, decide (r.x<U),
    four (fun i => (coord r.x i.1 * coord r.y i.2 * H / (4*U*U)).toUInt64)⟩

structure Target where
  a : W
  b : W
  c : W
  l : W
  e : W
deriving Inhabited

@[inline] def cut (a b : W) : W := if b ≤ a then a-b else 0

/-- Northern heights and costs are shifted up by one. -/
def target (south : Bool) (r : Beam) : Target :=
  ⟨r.a.toUInt64, r.b.toUInt64, r.c.toUInt64, r.l.toUInt64,
   if south then 0 else (H+2*(r.l+1)).toUInt64⟩

@[inline] def Target.eval (t : Target) (p : Point) : W :=
  let bx := times t.b p.x
  let q := if p.neg then max (cut t.a (times t.c p.x)) (cut bx t.a) else t.a+bx
  cut (q+3) t.l + t.e

abbrev Line (n : Nat) := Vector Four n
abbrev Book (n : Nat) := Vector (Line n) 14
variable {n : Nat}

/-- Search for a level near the preceding one. The result is checked
directly, so the search heuristic does not enter the soundness proof. -/
def locate (a : Line n) (p : Point) (x : W) : Nat → Nat → Nat
  | 0, k => k
  | fuel+1,k =>
    if h : k < n then
      if a[k].eval p.f < x then locate a p x fuel (k+1)
      else if k > 0 then
        if a[k-1].eval p.f ≥ x then locate a p x fuel (k-1)
        else k
      else k
    else k

structure Split (n : Nat) where
  i : Fin n
  j : Fin n
  w : W
  ok : Bool

def chooseLevel (a : Line (n+1)) (p : Point) (x : W) (k : Nat) : Split (n+1) :=
  let j := locate a p x (n+1) k
  if hj : j < n+1 then
    let hi := a[j].eval p.f
    let lo := a[j-1].eval p.f
    if lo < x then
      ⟨⟨j-1,by omega⟩,⟨j,hj⟩,ratio (hi-x) (hi-lo),decide (x ≤ hi)⟩
    else ⟨⟨j-1,by omega⟩,⟨j,hj⟩,d,true⟩
  else ⟨0,0,0,false⟩

structure Tally (n : Nat) where
  bins : Line n
  hint : Nat
  ok : Bool

@[inline] def increment (bins : Line n) (i : Fin n) (f : Four) (w : W) : Line n :=
  bins.set i.val ((bins.get i).add f w) i.isLt

def visit (a : Line (n+1)) (t : Target) (v : Tally (n+1)) (p : Point) : Tally (n+1) :=
  let s := chooseLevel a p (t.eval p) v.hint
  let u := increment v.bins s.i p.f s.w
  ⟨increment u s.j p.f (d-s.w), s.j.val, v.ok && s.ok⟩

def tally (a : Line (n+1)) (t : Target) (ps : List Point) : Tally (n+1) :=
  ps.foldl (visit a t) ⟨.replicate (n+1) Four.zero,0,true⟩

def blend (a b : Line n) (l r : W) : Line n :=
  a.zipWith (fun f g => four fun i => times (f.get i) l + times (g.get i) r) b

def credit (v u : Line n) (k part mass : W) : Line n :=
  v.zipWith (fun f g => four fun i =>
    f.get i + times (times (g.get i / k) part) mass) u

structure Paid (n : Nat) where
  book : Book n
  ok : Bool

def post (p : Book n) (a : K) (u : Line n) (k part mass : W) : Book n :=
  p.set a.val (credit (p.get a) u k part mass) a.isLt

structure Slice where
  i : Fin 13
  l : W
  r : W
  mass : W
  price : Target

def slice (south : Bool) (f : Law) (t : Tilt) (z : Lat) : Slice :=
  ⟨z.j,(z.left*H/z.span).toUInt64,(z.right*H/z.span).toUInt64,
    (z.w*50000).toUInt64,target south (beam f t z)⟩

def deposit (ps : List Point) (k : W) (hs : Book (n+1))
    (p : Paid (n+1)) (s : Slice) : Paid (n+1) :=
  let a := blend (hs.get s.i.castSucc) (hs.get s.i.succ) s.l s.r
  let u := tally a s.price ps
  let b := post p.book s.i.castSucc u.bins k s.l s.mass
  ⟨post b s.i.succ u.bins k s.r s.mass,p.ok && u.ok⟩

def paid (ps : List Point) (rows : List Slice) (hs : Book (n+1)) : Paid (n+1) :=
  rows.foldl (deposit ps ps.length.toUInt64 hs)
    ⟨.replicate 14 (.replicate (n+1) Four.zero),true⟩

end Fast

variable {n : Nat}

def allSigns : List SignPair := [(false,false),(true,false),(false,true),(true,true)]
def indices : List Ix := (List.finRange 14).flatMap fun k => allSigns.map fun s => (k,s)

@[inline] def storeFin {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Vector.ofFn f
  a.get

@[inline] def storeTwo {α : Type} (f : Bool → α) : Bool → α :=
  let a := f false
  let b := f true
  fun i => if i then b else a

def storeIx {α : Type} (f : Ix → α) : Ix → α :=
  let a := storeFin (fun j => storeTwo fun p => storeTwo fun q => f (j,p,q))
  fun i => a i.1 i.2.1 i.2.2

def cache (f : Fin n → Ix → Nat) : Fin n → Ix → Nat :=
  storeFin (fun j => storeIx (f j))

abbrev Mat := Ix → Ix → Nat

def table (f : Mat) : Mat := storeIx fun i => storeIx (f i)
def dotN (v w : Ix → Nat) : Nat := (indices.map fun i => v i * w i).sum

def massAt (a : Fast.Book n) (k : Fin n) (i : Ix) : Nat :=
  (((a.get i.1).get k).get i.2).toNat

def running (a : Fast.Book n) : Fin (n+1) → Ix → Nat :=
  cache (fun k i => ((List.finRange n).map fun j =>
    if j.val < k.val then massAt a j i else 0).sum)

def book (f : Fin n → Ix → Nat) : Fast.Book n :=
  .ofFn fun i => .ofFn fun j => Fast.four fun s => (f j (i,s)).toUInt64

/-- Matrix B is stored transposed for the first multiplication. -/
def limits (B : Mat) (v : Fin n → Ix → Nat) : Fast.Book n :=
  book (fun k i => dotN (B i) (v k) * H / (U*V))

def extraN (f : Law) (portion : Nat) (i j : Ix) : Nat :=
  portion*f.eps*U*reserve i*reserve j / (100*M*Q*Q)

def matN (f : Law) (portion : Nat) : Mat :=
  table fun i j => f.mat false i j + extraN f portion i j

def matS (f : Law) : Mat := table (f.mat true)
def trans (a : Mat) : Mat := table (fun i j => a j i)

def allowance (f : Law) (δ portion : Nat) (i : Ix) :=
  (100-portion)*f.eps*(M+δ)*reserve i / (100*Q)

def amount (A B : Mat) (v w y : Ix → Nat) (tie : Nat) (i : Ix) : Nat :=
  (indices.map (fun j =>
    (tie*A i j + (100-tie)*A j i)*v j +
    (tie*A j i + (100-tie)*A i j)*w j +
    100*B i j * y j)).sum * H / (100*U*V)

def testLevel (f : Law) (A B : Mat) (δ tie portion : Nat)
    (h : Fast.Book n) (v : Fin (n+1) → Ix → Nat) (w : Fin (n+2) → Ix → Nat) (k : Fin n) (i : Ix) : Bool :=
  decide (massAt h k i ≤ H + allowance f δ portion i +
    amount A B (v k.succ) (v k.castSucc) (w k.succ.castSucc) tie i)

structure Heights where
  tie : Nat
  portion : Nat
  steps : Nat
  data : Fast.Book (steps+1)

def high (f : Law) (g : Grid) (δ : Nat) (t : Tilt) (hs : Heights) : Bool :=
  let ps := g.lon.map Fast.point
  let a := Fast.paid ps (g.lat.map (Fast.slice false f t)) hs.data
  let A := matN f hs.portion
  let B := matS f
  let v := running a.book
  let r := limits (trans B) v
  let b := Fast.paid ps (g.lat.map (Fast.slice true f t)) r
  let w := running b.book
  decide (hs.tie ≤ 100) && decide (hs.portion ≤ 100) && a.ok && b.ok &&
    (List.finRange (hs.steps+1)).all fun l =>
      indices.all (testLevel f A B δ hs.tie hs.portion hs.data v w l)


namespace Packet

/-- Seven little-endian six-bit units per word, encoded as ASCII 48..111.
The data are untrusted inputs. A short or malformed packet supplies some
other candidate, which is subject to the very same mathematical tests. -/
def digit (b : ByteArray) (k : Nat) : Nat :=
  if h : k < b.size then (b[k].toNat-48)%64 else 0

def word (b : ByteArray) (i : Nat) : Nat :=
  let k := 7*i
  digit b k + 64*(digit b (k+1) + 64*(digit b (k+2) + 64*(digit b (k+3) +
    64*(digit b (k+4) + 64*(digit b (k+5) + 64*digit b (k+6))))))

def arr (b : ByteArray) (j : Nat) : Bool → K → K → Nat :=
  storeTwo fun s => storeFin fun i => storeFin fun k =>
    word b (j+i.val*28+(if s then 14 else 0)+k.val)

def law (s : String) : Law :=
  let b := s.toUTF8
  ⟨word b 0,word b 1,word b 2,word b 3,word b 4,
   arr b 5, arr b 397, arr b 789⟩

def grid (s : String) : Grid :=
  let b := s.toUTF8
  let z := word b 0
  let m := word b 1
  let t := word b 2
  let p := 3+5*z
  let q := p+2*m
  ⟨(List.range z).map (fun i =>
      let j := 3+5*i
      ⟨⟨word b j % 13, by omega⟩,word b (j+1),word b (j+2),word b (j+3),word b (j+4)⟩),
   (List.range m).map (fun i => ⟨word b (p+2*i), word b (p+2*i+1)⟩),
   (List.range t).map (fun i => ⟨word b (q+2*i), word b (q+2*i+1)⟩)⟩

def readHeights (b : ByteArray) (j : Nat) : Heights :=
  let a := word b j
  let steps := word b (a+2) % 129
  ⟨word b a, word b (a+1), steps,
    book (fun k i =>
      let v := (if i.2.1 then 14 else 0) + (if i.2.2 then 28 else 0)
      word b (a+3+56*k.val+v+i.1.val))⟩

def checkHigh (f : Law) (g : Grid) (δ : Nat) (w : String) : Bool :=
  let b := w.toUTF8
  g.tilt.zipIdx.all fun x => high f g δ x.1 (readHeights b x.2)

end Packet
end N18.Harmonic
