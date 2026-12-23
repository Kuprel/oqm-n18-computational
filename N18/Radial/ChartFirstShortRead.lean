import N18.Radial.ChartFirstShort

namespace N18.Radial.Fast.ShortProduct

def eval (x : Word) : List Word → Word
  | [] => Word.zero
  | a::p => a.add (mul x (eval x p))

def run : Tree → Route → Word
  | .leaf _ p,d => eval d.here.clamp p
  | .node v l r,d =>
    match d with
    | .stop x => Tree.direct true (.node v l r) x
    | .full _ => v
    | .left _ e => run l e
    | .right _ e => run r e
    | .both _ a b => (run l a).hull (run r b)

def negative (t : Table) (r : Route) :=
  let z := run t.neg r
  if t.odd then z.opp else z

def query (t : Table) : Scan → Word
  | .right r => run t.pos r
  | .left r => negative t r
  | .both p q => (run t.pos p).hull (negative t q)

def interpolate (u : Ends) (x y : Word) :=
  (mul u.p x).add (mul u.q y)

def pair (v : Duo) (l : Lookup) :=
  let x := query v.base l.route
  let y := query v.dest l.route
  (interpolate l.left x y).hull (interpolate l.right x y)

def value (t : Triple Library) (l : Lookup) (z u : Word) :=
  ((pair t.base.val l).add (mul z (pair t.lat.val l))).add (mul u (pair t.axis.val l))

def measure (v : Duo) (l : Lookup) (a b : Edges.PairIndex) (q : Edges.Request) :=
  let x := Edges.fetch v.base a q
  let y := Edges.fetch v.dest b q
  Values.mk ((interpolate l.left x y).hull (interpolate l.right x y)) y

def read (t : Library) (s : Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  let u := measure t.val l s.v₀ s.v₁ q
  let v := measure t.dx l s.x₀ s.x₁ q
  let z := measure t.dxx l s.xx₀ s.xx₁ q
  let c := (Edges.fetch t.dc s.c q).add (mul l.w u.dest)
  let cx := (Edges.fetch t.dcx s.cx q).add (mul l.w v.dest)
  Partials.mk u.mix v.mix z.mix c cx u.dest v.dest

def sample (t : Triple Library) (s : Triple Edges.Shelf) (l : Lookup) (q : Edges.Request) :=
  Triple.mk (read t.base s.base l q) (read t.lat s.lat l q) (read t.axis s.axis l q)

def hull (P : Triple Partials) (z u : Word) (f : Partials → Word) :=
  ((f P.base).add (mul z (f P.lat))).add (mul u (f P.axis))

def bounds (P : Triple Partials) (z u : Word) :=
  Partials.mk (hull P z u Partials.v) (hull P z u Partials.x) (hull P z u Partials.xx)
    (hull P z u Partials.c) (hull P z u Partials.cx) (hull P z u Partials.w) (hull P z u Partials.wx)

def rate (G : Geometry) (P : Partials) (i : Pair) :=
  (mul P.c (G.dc i)).add (mul P.w (G.dw i))

def slope (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :=
  (((mul P.cx (G.dc i)).add (mul P.wx (G.dw i))).add (mul B.lat.x (G.dz i))).add
    (mul B.axis.x (G.du i))

def swing (G : Geometry) (P : Partials) (v : Vector) (m : Matrix) (i : Pair) :=
  let u := mul (rate G P i) (v i)
  ((mul P.v (m i i)).add u).add u

def diagonal (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :=
  let d := G.dx i
  let x := (mul (mul P.xx d) d).add (mul P.x (G.ddx i i))
  let y := mul (slope G B P i) d
  let z := (((x.add y).add y).add (swing G B.lat G.dz G.ddz i)).add
    (swing G B.axis G.du G.ddu i)
  z.add (mul P.w (G.ddw i i))

def bound (G : Geometry) (A : Triple Library) (P : Triple Edges.Shelf) (l : Lookup)
    (p : Edges.Request) :=
  let B := sample A P l p
  let V := bounds B G.z G.u
  let d := save4 (diagonal G B V)
  Enclosure.mk V.v (G.grad B V) (diagWith d (G.hess B V))

def costs (U : RowFrame) (J : Edges.Store) (y : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := U.samples y
  let p := save2 fun a => Edges.request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (value t M.atVertex A.z M.u) (bound M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g => Corners.charge (x.get g.1).get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

def prices {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      cache fun k => costs row J (D.x.get k)

end N18.Radial.Fast.ShortProduct
