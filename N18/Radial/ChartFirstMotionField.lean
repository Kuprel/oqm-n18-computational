import N18.Radial.ChartFirstMotion

namespace N18.Radial.Fast.ShortProduct.Sparse

open Refine

/-- Only the two functions below need the full geometry. Their arguments
are supplied on demand for queries outside the diagonal. -/
@[noinline] def gradient (F : Frame) (y p x : Word) (B : Triple Partials) (V : Partials)
    (i : Pair) :=
  (refresh F y p x).grad B V i

@[noinline] def hessian (F : Frame) (y p x : Word) (B : Triple Partials) (V : Partials)
    (i j : Pair) :=
  (refresh F y p x).hess B V i j

def enclose (F : Frame) (y p x : Word) (d : Motion) (l : Lookup) (q : Edges.Request)
    (t : Triple Library) (s : Triple Edges.Shelf) :=
  let B := sample t s l q
  let V := bounds B F.B.z F.B.u
  let e := tensor d B V
  Enclosure.mk V.v (gradient F y p x B V) (diagWith e (hessian F y p x B V))

def column (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := project A F.p
  let u := nearbyX x r
  let k := { F.first with route := scan x }
  let l := { F.next with route := scan u }
  let q := Edges.request l.route
  let e := if flag then enclose F y p u (motion F y p u) l q else
    let G := refresh F y p u
    fun t s => Target.envelope G t s l q
  fun t s => Corners.mk (value t k A.z F.p.u) (e t s)

def flags (U : RowFrame) := save2 fun a => check (U.frames.get a)

def entries (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := Word.point R.W.φ.b
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => column (U.frames.get a) (K.get a) A R.r z p
  save2 fun b =>
    let t := R.sw.source b
    save2 fun a => C.get a t (J.get b)

def totals (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let x := entries U J K y ny
  save4 fun g =>
    let v := x.get g.1
    if R.top then Charges.price g.2 v.t v.f
    else Corners.charge v.get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

def vertex (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let x := entries U J K y ny
  save4 fun g => save2 fun a => Charges.net g.2 ((x.get g.1).get a)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      let K := flags row
      cache fun k => totals row J K (D.x.get k) (N.get k)

def field {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word)
    (J : Edges.Store) : Signed r c :=
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := flags row
      cache fun k => vertex row J K (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct.Sparse
