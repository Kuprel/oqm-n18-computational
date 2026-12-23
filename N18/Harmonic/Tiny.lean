import N18.Harmonic.Machine

/-!
# Integer integration of small cuts
A binary tree of longitudes stores the first two power sums. At each
latitude the upper demand is piecewise affine. On every piece a quadratic
upper price can be integrated by inspecting its Bernstein coefficients.
All scalings below are integral.
-/
namespace N18.Harmonic.Tiny

def L : Int := 1848000000000

def X (r : Ray) : Int := (r.x:Int) - U
def Y (r : Ray) : Int := (r.y:Int) - U

structure Curve where
  quad : Int
  base : Int
  err : Int

def Curve.check (c : Curve) (r : Ray) : Bool :=
  let diff := (Y r - c.base)*U*U - c.quad*X r*X r
  let e := c.err*U*U
  decide (-e ≤ diff ∧ diff ≤ e)

structure Mono where
  a : Int
  b : Int
deriving DecidableEq, Inhabited

@[inline] def Mono.eval (f : Mono) (x : Int) := f.a+f.b*x

structure Poly where
  a : Int
  b : Int
  c : Int
deriving Inhabited

@[inline] def Poly.eval (f : Poly) (x : Int) : Int := (f.c*x+f.b)*x+f.a

structure Stats where
  low : Int
  high : Int
  count : Int
  sum : Int
  square : Int
  span : Int

def Stats.mkFull (l h n a b : Int) : Stats := ⟨l,h,n,a,b,(h-l)*(h-l)⟩

def Stats.single (x : Int) : Stats := ⟨x,x,1,x,x*x,0⟩

def Stats.plus (p q : Stats) : Stats :=
  .mkFull (min p.low q.low) (max p.high q.high)
    (p.count+q.count) (p.sum+q.sum) (p.square+q.square)

@[inline] def Stats.apply (a : Stats) (p : Poly) : Int :=
  p.a*a.count + p.b*a.sum + p.c*a.square

inductive Tree where
  | leaf (r : Ray)
  | node (s : Stats) (l r : Tree)
deriving Inhabited

@[inline] def Tree.stats : Tree → Stats
  | .leaf r => .single (X r)
  | .node s _ _ => s

def link (a b : Tree) : Tree := .node (a.stats.plus b.stats) a b

def grow : Nat → Ray → List Ray → Tree
  | 0, a, rs => rs.foldl (fun u r => link u (.leaf r)) (.leaf a)
  | _+1, a, [] => .leaf a
  | n+1, a, b::rs =>
    let k := rs.length/2
    match (b::rs).drop k with
    | [] => grow 0 a (b::rs)
    | d::ds => link (grow n a ((b::rs).take k)) (grow n d ds)

def create : List Ray → Tree
  | [] => .leaf default
  | r::rs => grow 16 r rs

/-- The middle coefficient, doubled, is f(l)+f(h)-c(h-l)^2. -/
def positive (p : Poly) : Tree → Int
  | .leaf r => max 0 (p.eval (X r))
  | .node s l r =>
    let a := p.eval s.low
    let b := p.eval s.high
    if a ≤ 0 ∧ b ≤ 0 ∧ (0 ≤ p.c ∨ a+b ≤ p.c*s.span) then 0
    else if 0 ≤ a ∧ 0 ≤ b ∧ (p.c ≤ 0 ∨ p.c*s.span ≤ a+b) then s.apply p
    else positive p l + positive p r

structure Lines where
  pos : Mono
  mid : Mono
  neg : Mono

def lines (q : Beam) : Lines :=
  ⟨⟨((q.a:Int)+2-q.l)*U,q.b⟩,
   ⟨((q.a:Int)+2-q.l)*U,q.c⟩,
   ⟨(-(q.a:Int)+2-q.l)*U,-(q.b:Int)⟩⟩

def better (x : Int) (a b : Mono) : Mono :=
  if a.eval x < b.eval x then b else a

def best (l : Lines) (x : Int) : Mono :=
  better x (better x (better x ⟨0,0⟩ l.pos) l.mid) l.neg

structure Piece where
  line : Mono
  tree : Tree

def tack (p : Mono) (t : Tree) : List Piece → List Piece
  | [] => [⟨p,t⟩]
  | s::ss =>
    if p = s.line then ⟨p,link t s.tree⟩::ss else ⟨p,t⟩::s::ss

def form (c : Lines) : Tree → List Piece → List Piece
  | .leaf r, xs => tack (best c (X r)) (.leaf r) xs
  | .node s l r, xs =>
    let p := best c s.low
    if (best c s.high).eval s.high ≤ p.eval s.high then tack p (.node s l r) xs
    else form c l (form c r xs)

def pieces (t : Tree) (b : Beam) : List Piece := form (lines b) t []

def baseCost (ps : List Piece) : Int :=
  ps.foldl (fun z s =>
    z + (s.line.a*s.tree.stats.count + s.line.b*s.tree.stats.sum)) 0

structure Cell where
  lat : Lat
  ps : List Piece
  shift : Int
  base : Int

def cell (l : Law) (t : Tilt) (tree : Tree) (z : Lat) : Cell :=
  let b := beam l t z
  let ps := pieces tree b
  let sh := 2*((b.l:Int)+1)
  ⟨z, ps, sh, 2*baseCost ps + sh*U*tree.stats.count⟩

/-- Price coefficients in units of H, indexed by the fourteen latitude knots. -/
abbrev Offer := K → Poly

def denominator (i : Ix) : Int := (M:Int)*reserve i*Q

def corner (p : Poly) (s : SignPair) : Int :=
  p.a + (if s.1 then -p.b else p.b) + (if s.2 then -p.c else p.c)

/-- Coefficients of the affine function of X,Y in the cut test,
    with common scale H times the row denominator. -/
def terms (f : Law) (δ : Nat) (w : Offer) (i : Ix) (s : Bool) (k : K) : Poly :=
  let d := denominator i
  let c := (δ:Int)*Q*Q*50
  let a : Int := f.mat s i (k,false,false)
  let b : Int := f.mat s i (k,true,false)
  let u : Int := f.mat s i (k,false,true)
  let v : Int := f.mat s i (k,true,true)
  let p := if s then (⟨0,0,0⟩ : Poly) else w k
  let e : Int := if s then 0 else (M:Int)*reserve i*δ*f.eps*reserve (k,false,false)
  ⟨d*p.a + c*(a+v) + e,d*p.b + c*(a-b),d*p.c + c*(a-u)⟩

def interp (p : Offer) (z : Lat) : Poly :=
  let a := p z.j.castSucc
  let b := p z.j.succ
  let u := L / (z.span:Int)
  let l := u*z.left
  let r := u*z.right
  ⟨l*a.a+r*b.a,l*a.b+r*b.b,l*a.c+r*b.c⟩

/-- The resulting polynomial takes the signed *integer* abscissa.
    Its denominator has acquired a further factor L U³. -/
def upper (q : Curve) (p : Poly) : Poly :=
  ⟨(p.a*U + p.c*q.base + (p.c.natAbs:Int)*q.err)*(U*U:Nat),
   p.b*(U*U:Nat),p.c*q.quad⟩

def extra (ps : List Piece) (p : Poly) (k : Int) : Int :=
  ps.foldl (fun a s =>
    a + positive ⟨p.a-k*s.line.a, p.b-k*s.line.b, p.c⟩ s.tree) 0

def multiplier (i : Ix) := denominator i * L * U * U

def evaluate (q : Curve) (v w : Offer) (k : Int) (c : Cell) : Int :=
  let n := upper q (interp v c.lat)
  let s := upper q (interp w c.lat)
  let a := extra c.ps {n with a := n.a-k*c.shift*U} k
  let b := extra c.ps s k
  (k*c.base + a+b)*c.lat.w

def ceiling (δ : Nat) (w : Offer) (i : Ix) (length : Nat) :=
  (denominator i * H + (δ:Int)*Q*Q*corner (w i.1) i.2) * (2*U:Nat)*length*L*U*U*U

@[noinline] def rowSum (q : Curve) (n s : Vector Poly 14) (k : Int) (cs : List Cell) :=
  cs.foldl (fun a c => a + evaluate q n.get s.get k c) 0

def row (q : Curve) (f : Law) (δ : Nat) (w : Offer) (i : Ix) (cs : List Cell) : Int :=
  let n := Vector.ofFn (terms f δ w i false)
  let s := Vector.ofFn (terms f δ w i true)
  rowSum q n s (multiplier i) cs

def test (q : Curve) (f : Law) (δ : Nat) (length : Nat) (w : Offer) (cs : List Cell) (i : Ix) : Bool :=
  reserve i == 0 || decide (row q f δ w i cs ≤ ceiling δ w i length)

/-- The second sign is redundant for rows without the second harmonic.
Both the path and its premise are checked. -/
def sameSigns (f : Law) (w : Offer) : Bool :=
  (List.finRange 14).all fun k => (w k).c == 0 &&
    (List.finRange 14).all fun j => f.extra false k j == 0 && f.extra true k j == 0

def narrow : List Ix := (List.finRange 14).flatMap fun k => [(k,false,false),(k,true,false)]

def low (q : Curve) (f : Law) (g : Grid) (δ : Nat) (t : Tilt) (w : Offer) (tree : Tree) : Bool :=
  let cs := g.lat.map (cell f t tree)
  let which := if sameSigns f w then narrow else indices
  which.all (test q f δ g.lon.length w cs)

def readOffer (b : ByteArray) (index : Nat) : Offer :=
  storeFin fun k =>
    let offset := 42*index+k.val
    let v := fun n => (Packet.word b (offset+n):Int)-2*H
    ⟨v 0,v 14,v 28⟩

def checkLow (q : Curve) (f : Law) (g : Grid) (δ : Nat) (w : String) : Bool :=
  let b := w.toUTF8
  let tree := create g.lon
  g.tilt.zipIdx.all fun x => low q f g δ x.1 (readOffer b x.2) tree

end N18.Harmonic.Tiny
