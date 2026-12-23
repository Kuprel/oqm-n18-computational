import N18.Radial.ChartFirstLedger

namespace N18.Radial.Fast.ShortProduct.RouteCache

open Refine

def square (f : Matrix) := save4 fun i => save4 (f i)

def matrix (d : Four (Four Word)) (i j : Pair) := at4 (at4 d i) j

def buffer (F : Frame) :=
  let h := square F.h
  let u := square F.u
  let w := square F.w
  { F with h := matrix h, u := matrix u, w := matrix w }

def prepare (U : RowFrame) :=
  { U with frames := save2 fun a => buffer (U.frames.get a) }

/-- All longitude cells in the same row use the same bound on the posted rate. -/
def prepaid (R : Row) :=
  let A := R.L.anchor Word.zero
  save4 fun g =>
    let T := R.sw.rates g
    let E := T.bound A R.W
    let e := square E.h
    ((T.val A).a, Enclosure.mk E.v (at4 (save4 E.g)) (matrix e))

/-- Store the route and pre-evaluated derivative data before selecting either source. -/
structure Cursor where
  point : Lookup
  z : Word
  u : Word
  bounds : Triple Library → Triple Edges.Shelf → Enclosure

def stage (top : Bool) (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := Fused.project A F.p
  let u := Fused.nearbyX x r
  let k := { F.first with route := Fused.scan x }
  let l := { F.next with route := Fused.scan u }
  let q := Edges.request l.route
  let e := if flag then
      let d := Fused.motion F y p u
      if top then Fused.enclose F y p u d l q
      else Ledger.enclose (Ledger.shape F y p u) d l q
    else
      let G := refresh F y p u
      fun t s => Target.envelope G t s l q
  Cursor.mk k A.z F.p.u e

def get (a : Cursor) (t : Triple Library) (s : Triple Edges.Shelf) :=
  Corners.mk (Fused.value t a.point a.z a.u) (a.bounds t s)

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
      let row := prepare (f.row top ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      let C := prepaid row.R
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

end N18.Radial.Fast.ShortProduct.RouteCache
