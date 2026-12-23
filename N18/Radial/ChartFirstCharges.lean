import N18.Radial.ChartFirstSetup

namespace N18.Radial.Fast.ShortProduct.Charges

open Refine

/-- Signed endpoints avoid constructing an auxiliary enclosure for each sign. -/
@[inline] def lower (s : Bool) (v : Word) := if s then v.a else -v.b
@[inline] def upper (s : Bool) (v : Word) := if s then v.b else -v.a

def net (s : Bool) (x : Corners) :=
  let fee := up (sum4 fun i => max 0 (upper s (x.e.h i i))) 8
  lower s x.v - fee

def active (s : Bool) (E : Enclosure) : Pair → Int :=
  if upper s E.v < 0 then fun _ => 0 else
  if lower s E.v < 0 then fun i => min (lower s (E.h i i)) 0 else
    fun i => lower s (E.h i i)

def price (s : Bool) (x y : Corners) :=
  let a := active s x.e
  let b := active s y.e
  let fee := up (sum4 fun i => max 0 (-(a i + b i))) 8
  max 0 (upper s x.v) + max 0 (upper s y.v) + fee

def totals (U : RowFrame) (J : Edges.Store) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := samples U y ny
  let p := save2 fun a => Edges.request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (value t M.atVertex A.z M.u) (bound M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g =>
    let v := x.get g.1
    if R.top then price g.2 v.t v.f
    else Corners.charge v.get g.2 R.top (R.sw.rates g) A R.W (R.sw.delta g)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Edges.Store) : Field r c :=
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row top ((l.get j).line b t) w).freeze
      cache fun k => totals row J (D.x.get k) (N.get k)


def vertex (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := Word.point R.W.φ.b
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => Static.column (U.frames.get a) (K.get a) A R.r z p
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a => C.get a t (J.get b)
  save4 fun g => save2 fun a => net g.2 ((x.get g.1).get a)

def field {r : Fin 13 → Nat} {c : Nat}
    (D : Board r c) (A : Input) (b t : Word) (J : Edges.Store) : Signed r c :=
  let N := cache fun i => normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := Locked.flags row
      cache fun k => vertex row J K (D.x.get k) (N.get k)


end N18.Radial.Fast.ShortProduct.Charges
