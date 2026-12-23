import N18.Radial.ChartMidJetBorrow

namespace N18.Radial.Fast.ShortProduct.Borrow

open Refine

def ceiling (F : Frame) (y p x : Word) (d : Sparse.Motion) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :=
  let B := sample t s l q
  let V := Fused.bounds B F.B.z F.B.u
  let e := Fused.tensor d B V
  Enclosure.mk V.v (Sparse.gradient F y p x B V) (diagWith e (Sparse.hessian F y p x B V))

def floor (G : Geometry) (d : Sparse.Motion) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :=
  let B := sample t s l q
  let V := Fused.bounds B G.z G.u
  let e := Fused.tensor d B V
  Enclosure.mk V.v (Ledger.grad G B V) (diagWith e (Ledger.hess G B V))

def get (a : RouteCache.Cursor) (t : Triple Library) (s : Triple Edges.Shelf) :=
  Corners.mk (value t a.point a.z a.u) (a.bounds t s)

def stage (top : Bool) (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := Fused.project A F.p
  let u := Fused.nearbyX x r
  let k := { F.first with route := Fused.scan x }
  let l := { F.next with route := Fused.scan u }
  let q := Edges.request l.route
  if flag then
    let d := Fused.motion F y p u
    if top then RouteCache.Cursor.mk k A.z F.p.u (ceiling F y p u d l q)
    else
      let G := JetCache.shape F y p u d
      RouteCache.Cursor.mk k A.z F.p.u (floor G d l q)
  else
    let G := refresh F y p u
    RouteCache.Cursor.mk k A.z F.p.u (fun t s => Target.envelope G t s l q)

def entries (top : Bool) (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := Word.point R.W.φ.b
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => stage top (U.frames.get a) (K.get a) A R.r z p
  save2 fun b =>
    let t := R.sw.source b
    save2 fun a => get (C.get a) t (J.get b)

def totals (U : RowFrame) (J : Edges.Store) (K : Two Bool) (C : Four (Int × Enclosure)) (y ny : Word) :=
  let R := U.R
  let x := entries R.top U J K y ny
  save4 fun g =>
    let v := x.get g.1
    if R.top then Charges.price g.2 v.t v.f
    else Ledger.charge v.get g.2 R.top (at4 C g) (R.sw.delta g)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  let N := cache fun i => Fused.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := RouteCache.prepare (f.row top ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      let C := RouteCache.prepaid row.R
      cache fun k => totals row J K C (D.x.get k) (N.get k)

def vertex (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let x := entries true U J K y ny
  save4 fun g => save2 fun a => Charges.net g.2 ((x.get g.1).get a)

def field {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word)
    (J : Edges.Store) : Signed r c :=
  let N := cache fun i => Fused.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      cache fun k => vertex row J K (D.x.get k) (N.get k)

def line {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (I : Input)
    (J : Edges.Store) (b : Bool → Word) (t : Word) :=
  save2 fun i => field D I (b i) t J

end N18.Radial.Fast.ShortProduct.Borrow
