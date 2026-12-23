import N18.Radial.ChartMidJetBorrow

namespace N18.Radial.Fast.ShortProduct.DirectPath

open Edges

/-- Least significant digits record the earliest turns. -/
structure Leaf where
  key : Nat
  point : Word

structure Junction where
  key : Nat
  l : Nat
  r : Nat

def locate : Nat → Route → Option Leaf
  | 0,.stop x => some ⟨0,x.clamp⟩
  | n+1,.left _ p => (locate n p).map fun k => ⟨2*k.key,k.point⟩
  | n+1,.right _ p => (locate n p).map fun k => ⟨2*k.key+1,k.point⟩
  | _,_ => none

def select : Nat → Mark → Option Junction
  | _+1,.both l r => some ⟨1,l,r⟩
  | n+1,.left p => (select n p).map fun k => ⟨2*k.key,k.l,k.r⟩
  | n+1,.right p => (select n p).map fun k => ⟨2*k.key+1,k.l,k.r⟩
  | _,_ => none

def leaf (n i : Nat) (t : @& Tree) : Option (List Word) :=
  match n,t with
  | 0,.leaf _ p => some p
  | m+1,.node _ l r =>
    if i % 2 = 0 then leaf m (i/2) l else leaf m (i/2) r
  | _,_ => none

def junction (n i : Nat) (t : @& Tree) (k : @& Index) : Option Index :=
  match n,t,k with
  | m+1,.node _ l r,.node _ _ a b =>
    if i = 1 then some k
    else if i % 2 = 0 then junction m (i/2) l a else junction m (i/2) r b
  | _,_,_ => none

abbrev Leaves := Cache 2048 (Option (List Word))
abbrev Nodes := Cache 2048 (Option Index)

def roots (t : Tree) : Leaves := cache fun i => leaf 11 i.val t

def borders (t : Tree) (k : Option Index) : Nodes :=
  cache fun i => k.bind (junction 11 i.val t)

def leafAt (p : @& Leaves) (e : @& Leaf) :=
  if h : e.key < 2048 then p.get ⟨e.key,h⟩ else none

def edgeAt (p : @& Nodes) (e : @& Junction) :=
  if h : e.key < 2048 then p.get ⟨e.key,h⟩ else none

def atom (p : @& Leaves) (t : @& Tree) (r : @& Route) (k : @& Option Leaf) :=
  match k with
  | none => Borrow.run t r
  | some e =>
    match leafAt p e with
    | none => Borrow.run t r
    | some a => Borrow.eval e.point a

def cross (p : @& Nodes) (t : @& Tree) (k : @& Option Index) (r : @& Route)
    (m : @& Mark) (x : @& Option Junction) :=
  match x with
  | none => Borrow.reach t k r m
  | some e =>
    match edgeAt p e with
    | some (.node ls rs _ _) =>
      (ls[e.l]?.getD Word.zero).hull (rs[e.r]?.getD Word.zero)
    | _ => Borrow.reach t k r m

structure Signs (α : Type) where
  pos : α
  neg : α

def endpoints (t : Table) : Signs Leaves := ⟨roots t.pos,roots t.neg⟩

def parts (t : Table) (i : PairIndex) : Signs Nodes :=
  ⟨borders t.pos i.pos,borders t.neg i.neg⟩

def index : Scan → Option Leaf
  | .left p | .right p => locate 11 p
  | .both .. => none

def hint : Request → Option Junction
  | .left _ m | .right _ m => select 11 m
  | .both .. => none

def query (t : @& Table) (s : @& Signs Leaves) (r : @& Scan) (k : @& Option Leaf) :=
  match r with
  | .right p => atom s.pos t.pos p k
  | .left p =>
    let v := atom s.neg t.neg p k
    if t.odd then v.oppB else v
  | .both .. => Borrow.query t r

def fetch (t : @& Table) (i : @& PairIndex) (s : @& Signs Nodes)
    (r : @& Request) (x : @& Option Junction) :=
  match r with
  | .right p m => cross s.pos t.pos i.pos p m x
  | .left p m =>
    let v := cross s.neg t.neg i.neg p m x
    if t.odd then v.opp else v
  | .both .. => Borrow.fetch t i r

end N18.Radial.Fast.ShortProduct.DirectPath
