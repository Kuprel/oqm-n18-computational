import N18.Majority.Prices
/-!
# Joint check for one tilt

The four values at each knot index the signs of the first two
cosine coordinates. The sum includes the row weights only once.
-/
namespace N18.Majority
open Harmonic Harmonic.Fast
variable {n : Nat}

def visitCost (a : Line (n+1)) (south : Bool) (v : Tally (n+1)) (q : Item) : Tally (n+1) :=
  let p := q.node.pt
  let s := chooseLevel a p (if south then q.cost else H+q.cost).toUInt64 v.hint
  let u := increment v.bins s.i p.f s.w
  ⟨increment u s.j p.f (d-s.w),s.j.val,v.ok && s.ok⟩

def tallyCosts (a : Line (n+1)) (south : Bool) (qs : List Item) : Tally (n+1) :=
  qs.foldl (visitCost a south) ⟨.replicate (n+1) Four.zero,0,true⟩

structure Ledger (n : Nat) where
  book : Volume n
  ok : Bool
  bill : Bill

def start (n : Nat) : Ledger n := ⟨.replicate 34 (.replicate n Four.zero),true,.replicate 34 (0,0,0,0)⟩

def postCost (p : Volume n) (a : Pos) (u : Line n) (k part mass : W) : Volume n :=
  p.set a.val (credit (p.get a) u k part mass) a.isLt

def Hat.left (s : Hat) := (s.l*H/s.span).toUInt64
def Hat.right (s : Hat) := (s.r*H/s.span).toUInt64
def Hat.mass (s : Hat) := (s.w*V/(6*U)).toUInt64

def pay (south : Bool) (g : Field) (w : Quote) (hs : Volume (n+1))
    (p : Ledger (n+1)) (row : Row) : Ledger (n+1) :=
  let s := row.hat
  let a := blend (hs.get s.j.castSucc) (hs.get s.j.succ) s.left s.right
  let u := tallyCosts a south row.items
  let k := row.items.length.toUInt64
  let b := postCost p.book s.j.castSucc u.bins k s.left s.mass
  ⟨postCost b s.j.succ u.bins k s.right s.mass,p.ok && u.ok,addBill south g w p.bill row⟩

abbrev Cumul (n : Nat) := Vector (Sheet Nat) n
def cache (f : Fin n → Place → Nat) : Cumul n :=
  .ofFn (fun j => fillSheet (f j))
def scan (a : Cumul n) (k : Fin n) := lookup (a.get k)

abbrev Square := Sheet (Sheet Nat)
def table (f : Matrix) : Square := fillSheet fun i => fillSheet (f i)
def cells (a : Square) (i j : Place) := lookup (lookup a i) j
def dotN (v w : Place → Nat) : Nat := (allPlaces.map fun i => v i * w i).sum

def massAt (a : Volume n) (k : Fin n) (i : Place) : Nat :=
  (((a.get i.1).get k).get i.2).toNat

def running (a : Volume n) : Cumul (n+1) :=
  cache (fun k i => ((List.finRange n).map fun j =>
    if j.val < k.val then massAt a j i else 0).sum)

def book (f : Fin n → Place → Nat) : Volume n :=
  .ofFn fun i => .ofFn fun j => Fast.four fun s => (f j (i,s)).toUInt64

/-- Matrix B is stored transposed for the first multiplication. -/
def limits (B : Matrix) (v : Fin n → Place → Nat) : Volume n :=
  book (fun k i => dotN (B i) (v k) * H / (U*V))

def extraN (f : Model) (portion : Nat) (i j : Place) : Nat :=
  portion*f.reserve*U*reserveN i*reserveN j / (100*M*weightDen*weightDen)

def matN (f : Model) (portion : Nat) : Square :=
  table fun i j => f.mat false i j + extraN f portion i j

def matS (f : Model) : Square := table (f.mat true)
def trans (a : Matrix) : Matrix := fun i j => a j i

def allowance (f : Model) (δ portion : Nat) (i : Place) :=
  (100-portion)*f.reserve*(M+δ)*reserveN i / (100*weightDen)

def amount (A B : Matrix) (v w y : Place → Nat) (tie : Nat) (i : Place) : Nat :=
  (allPlaces.map (fun j =>
    (tie*A i j + (100-tie)*A j i)*v j +
    (tie*A j i + (100-tie)*A i j)*w j +
    100*B i j * y j)).sum * H / (100*U*V)

def testLevel (f : Model) (A B : Matrix) (δ tie portion : Nat)
    (h : Volume n) (v : Fin (n+1) → Place → Nat) (w : Fin (n+2) → Place → Nat) (k : Fin n) (i : Place) : Bool :=
  decide (massAt h k i ≤ H) || decide (massAt h k i ≤ H + allowance f δ portion i +
    amount A B (v k.succ) (v k.castSucc) (w k.succ.castSucc) tie i)

def payNorth (f : Model) (g : Spec) (t : Tilt) (w : Quote) (hs : Volume (n+1)) :=
  let ps := g.north.map mkNode
  let field := kernels false f g.delta
  g.ns.foldl (fun a z => pay false field w hs a (northRow f t ps z)) (start (n+1))

def paySouth (p : Vertex) (g : Spec) (t : Tilt) (w : Quote) (hs : Volume (n+1)) :=
  let ps := (g.south.map mkNode).toArray
  let field := kernels true p.law g.delta
  g.ts.foldl (fun a z =>
    let rows := five p.law (p.tops z) (g.eps*1000000) t ps z
    rows.foldl (pay true field w hs) a) (start (n+1))

structure Verdict where
  north : Bool
  south : Bool
  levels : Bool
  prices : Bool
deriving Repr

def inspectRow (p : Vertex) (g : Spec) (t : Tilt) (hs : Witness) : Verdict :=
  let f := p.law
  let a := payNorth f g t hs.tag hs.data
  let A := matN f hs.incl
  let B := matS f
  let v := running a.book
  let r := limits (trans (cells B)) (scan v)
  let b := paySouth p g t hs.tag r
  let w := running b.book
  let ok := (List.finRange (hs.steps+1)).all fun l =>
    allPlaces.all (testLevel f (cells A) (cells B) g.delta hs.tie hs.incl hs.data (scan v) (scan w) l)
  ⟨a.ok,b.ok,ok,priceOK g.delta hs.tag a.bill b.bill⟩

def accept (p : Vertex) (g : Spec) (t : Tilt) (hs : Witness) : Bool :=
  let v := inspectRow p g t hs
  decide (hs.tie ≤ 100) && decide (hs.incl ≤ 100) &&
    v.north && v.south && v.levels && v.prices

end N18.Majority
