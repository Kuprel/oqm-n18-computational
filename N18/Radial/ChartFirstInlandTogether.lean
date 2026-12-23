import N18.Radial.ChartMidShortHorner

namespace N18.Radial.Fast.ShortProduct.Together

abbrev Pair := Word × Word

/-- Parallel readings of two polynomials at the same interval. -/
inductive Store where
  | fallback (x y : Tree)
  | leaf (p : Couplet.Chain) (xs ys : List Word)
  | joint (a b : Word) (x y : Tree) (l r : Store)

def make : Tree → Tree → Store
  | .node a l r,.node b m n =>
    .joint a b (.node a l r) (.node b m n) (make l m) (make r n)
  | .leaf a xs,.leaf b ys =>
    match Couplet.pack xs.reverse ys.reverse with
    | some p => .leaf p xs ys
    | none => .fallback (.leaf a xs) (.leaf b ys)
  | x,y => .fallback x y

def terms (x : @& Word) (p : @& Couplet.Chain)
    (xs ys : @& List Word) : Pair :=
  if Fused.fixed x then
    match ShortHorner.run p x with
    | some z => z
    | none => (Fused.eval x xs,Fused.eval x ys)
  else (Fused.eval x xs,Fused.eval x ys)

@[inline] def hull (a b : Pair) : Pair :=
  (a.1.hull b.1,a.2.hull b.2)

def run (s : @& Store) (d : @& Route) : Pair :=
  match s with
  | .fallback x y => (Fused.run x d,Fused.run y d)
  | .leaf p xs ys => terms d.here.clamp p xs ys
  | .joint a b x y l r =>
    match d with
    | .full _ => (a,b)
    | .stop u => (Tree.direct true x u,Tree.direct true y u)
    | .left _ z => run l z
    | .right _ z => run r z
    | .both _ z t => hull (run l z) (run r t)

structure Shelf where
  pos : Store
  neg : Store
  flipA : Bool
  flipB : Bool

def shelf (p q : Table) : Shelf :=
  ⟨make p.pos q.pos,make p.neg q.neg,p.odd,q.odd⟩

def negative (s : @& Shelf) (r : @& Route) : Pair :=
  let v := run s.neg r
  (if s.flipA then v.1.oppB else v.1, if s.flipB then v.2.oppB else v.2)

def query (s : @& Shelf) (d : @& Scan) : Pair :=
  match d with
  | .right r => run s.pos r
  | .left r => negative s r
  | .both l r => hull (run s.pos l) (negative s r)

end N18.Radial.Fast.ShortProduct.Together
