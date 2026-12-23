import N18.Radial.ChartFastEdges

namespace N18.Radial.Fast


namespace Edges

structure PairIndex where
  pos : Option Index
  neg : Option Index

def indexes (t : Table) : PairIndex :=
  ⟨(prepare 11 t.pos).map Compiled.ix, (prepare 11 t.neg).map Compiled.ix⟩

structure Shelf where
  v₀ : PairIndex
  v₁ : PairIndex
  x₀ : PairIndex
  x₁ : PairIndex
  xx₀ : PairIndex
  xx₁ : PairIndex
  c : PairIndex
  cx : PairIndex

def shelf (t : Library) : Shelf :=
  ⟨indexes t.val.base,indexes t.val.dest,indexes t.dx.base,indexes t.dx.dest,
    indexes t.dxx.base,indexes t.dxx.dest,indexes t.dc,indexes t.dcx⟩

def shelves (t : Triple Library) : Triple Shelf :=
  ⟨shelf t.base,shelf t.lat,shelf t.axis⟩

def load (f : Bool → Triple Library) := save2 fun a => shelves (f a)

inductive Request where
  | left (p : Route) (m : Mark)
  | right (p : Route) (m : Mark)
  | both (p q : Route) (m n : Mark)

def request : Scan → Request
  | .left p => .left p (mark 11 p)
  | .right p => .right p (mark 11 p)
  | .both p q => .both p q (mark 11 p) (mark 11 q)

@[inline] def reach (t : Tree) (k : Option Index) (r : Route) (m : Mark) :=
  match k with
  | none => t.run false r
  | some i => run t i m

def fetch (T : Table) (I : PairIndex) : Request → Word
  | .left p m =>
    let a := reach T.neg I.neg p m
    if T.odd then a.opp else a
  | .right p m => reach T.pos I.pos p m
  | .both p q m n =>
    let a := reach T.neg I.neg q n
    (reach T.pos I.pos p m).hull (if T.odd then a.opp else a)

def measure (v : Duo) (u : Lookup) (a b : PairIndex) (p : Request) :=
  let l := fetch v.base a p
  let r := fetch v.dest b p
  Values.mk ((u.left.apply l r).hull (u.right.apply l r)) r

def read (t : Library) (S : Shelf) (l : Lookup) (p : Request) :=
  let u := measure t.val l S.v₀ S.v₁ p
  let v := measure t.dx l S.x₀ S.x₁ p
  let z := measure t.dxx l S.xx₀ S.xx₁ p
  let c := (fetch t.dc S.c p).add (l.w.prod u.dest)
  let cx := (fetch t.dcx S.cx p).add (l.w.prod v.dest)
  Partials.mk u.mix v.mix z.mix c cx u.dest v.dest

def sample (A : Triple Library) (P : Triple Shelf) (l : Lookup) (p : Request) :=
  Triple.mk (read A.base P.base l p) (read A.lat P.lat l p) (read A.axis P.axis l p)

def bound (G : Geometry) (A : Triple Library) (P : Triple Shelf) (l : Lookup) (p : Request) :=
  let B := sample A P l p
  let V := B.bounds G.z G.u
  Enclosure.mk V.v (G.grad B V) (G.hess B V)

abbrev Store := Two (Triple Shelf)

def value (U : RowFrame) (J : Store) (y : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := U.samples y
  let p := save2 fun a => request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (M.value t A.z) (bound M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g => Corners.charge (x.get g.1).get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

def prices {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Store) : Field r c :=
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      cache fun k => value row J (D.x.get k)

end Edges
end N18.Radial.Fast
