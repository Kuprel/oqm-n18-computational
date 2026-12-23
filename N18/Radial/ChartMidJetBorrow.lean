import N18.Radial.ChartFirstJetCache

namespace N18.Radial.Fast.ShortProduct.Borrow

open Refine

/-- Queries only read the shared coefficient list and path. -/
def descend (x : @& Word) (p : @& List Word) : Word :=
  match p with
  | [] => Word.zero
  | a::as =>
    let y := descend x as
    let z := (0:UInt64).toInt64
    if Bolt.nearby y then
      let l := Bolt.floor (if z ≤ y.lo then x.lo else x.hi) y.lo
      let h := -Bolt.floor (if y.hi ≤ z then -x.lo else -x.hi) y.hi
      Fused.addPair a l h
    else a.sumB (x.prod y)

def eval (x : @& Word) (p : @& List Word) :=
  if Fused.fixed x then descend x p else Bolt.eval x p

def run (t : @& Tree) (d : @& Route) : Word :=
  match t with
  | .leaf _ p => eval d.here.clamp p
  | .node v l r =>
    match d with
    | .stop x => Tree.direct true (.node v l r) x
    | .full _ => v
    | .left _ e => run l e
    | .right _ e => run r e
    | .both _ a b => (run l a).hull (run r b)

def negative (t : @& Table) (r : @& Route) :=
  let z := run t.neg r
  if t.odd then z.oppB else z

def query (t : @& Table) (r : @& Scan) : Word :=
  match r with
  | .right p => run t.pos p
  | .left p => negative t p
  | .both p q => (run t.pos p).hull (negative t q)

def pair (v : @& Duo) (l : @& Lookup) :=
  let x := query v.base l.route
  let y := query v.dest l.route
  (Fused.interpolate l.left x y).hull (Fused.interpolate l.right x y)

def value (t : @& Triple Library) (l : @& Lookup) (z u : @& Word) :=
  Fused.acc (Fused.acc (pair t.base.val l) z (pair t.lat.val l)) u (pair t.axis.val l)

open Edges

def visit (t : @& Tree) (k : @& Index) (m : @& Mark) : Word :=
  match t,k,m with
  | t', _, .slow p => t'.run false p
  | .leaf v _, _, _ => v
  | .node v _ _, _, .full => v
  | .node _ l _, .node _ _ a _, .left p => visit l a p
  | .node _ _ r, .node _ _ _ b, .right p => visit r b p
  | .node _ _ _, .node ls rs _ _, .both i j =>
    (ls[i]?.getD Word.zero).hull (rs[j]?.getD Word.zero)
  | _, _, _ => Word.zero

@[inline] def reach (t : @& Tree) (k : @& Option Index) (r : @& Route) (m : @& Mark) :=
  match k with
  | none => t.run false r
  | some i => visit t i m

def fetch (T : @& Table) (I : @& PairIndex) (q : @& Request) : Word :=
  match q with
  | .left p m =>
    let a := reach T.neg I.neg p m
    if T.odd then a.opp else a
  | .right p m => reach T.pos I.pos p m
  | .both p q m n =>
    let a := reach T.neg I.neg q n
    (reach T.pos I.pos p m).hull (if T.odd then a.opp else a)

def measure (v : @& Duo) (l : @& Lookup) (a b : @& PairIndex) (q : @& Request) :=
  let x := fetch v.base a q
  let y := fetch v.dest b q
  Values.mk ((Fused.interpolate l.left x y).hull (Fused.interpolate l.right x y)) y

def read (t : @& Library) (s : @& Shelf) (l : @& Lookup) (q : @& Request) :=
  let u := measure t.val l s.v₀ s.v₁ q
  let v := measure t.dx l s.x₀ s.x₁ q
  let z := measure t.dxx l s.xx₀ s.xx₁ q
  let c := Fused.acc (fetch t.dc s.c q) l.w u.dest
  let cx := Fused.acc (fetch t.dcx s.cx q) l.w v.dest
  Partials.mk u.mix v.mix z.mix c cx u.dest v.dest

def sample (t : @& Triple Library) (s : @& Triple Shelf) (l : @& Lookup) (q : @& Request) :=
  Triple.mk (read t.base s.base l q) (read t.lat s.lat l q) (read t.axis s.axis l q)

end N18.Radial.Fast.ShortProduct.Borrow
