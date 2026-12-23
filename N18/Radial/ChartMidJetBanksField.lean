import N18.Radial.ChartMidJetBanksRead

namespace N18.Radial.Fast.ShortProduct.Banks

open Refine
open DirectPath (Junction hint)

def ceiling (F : Frame) (y p x : Word) (d : Sparse.Motion) (l : Lookup) (q : Edges.Request)
    (j : Option Junction) (a : Source) :=
  let B := sample a l q j
  let V := Fused.bounds B F.B.z F.B.u
  let e := Fused.tensor d B V
  Enclosure.mk V.v (Sparse.gradient F y p x B V) (diagWith e (Sparse.hessian F y p x B V))

def floor (G : Geometry) (d : Sparse.Motion) (l : Lookup) (q : Edges.Request)
    (j : Option Junction) (a : Source) :=
  let B := sample a l q j
  let V := Fused.bounds B G.z G.u
  let e := Fused.tensor d B V
  Enclosure.mk V.v (Ledger.grad G B V) (diagWith e (Ledger.hess G B V))

def stage (top : Bool) (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := Fused.project A F.p
  let u := Fused.nearbyX x r
  let k := { F.first with route := Fused.scan x }
  let l := { F.next with route := Fused.scan u }
  let q := Edges.request l.route
  let j := hint q
  let e := if flag then
    let d := Fused.motion F y p u
    if top then ceiling F y p u d l q j
    else floor (JetCache.shape F y p u d) d l q j
  else
    let G := refresh F y p u
    fun a => Target.envelope G a.t a.s l q
  fun a => Corners.mk (Ramp.value a.t k A.z F.p.u) (e a)

def entries (top : Bool) (U : RowFrame) (J : Two Source) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := Word.point R.W.φ.b
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => stage top (U.frames.get a) (K.get a) A R.r z p
  save2 fun b => save2 fun a => C.get a (J.get b)

def totals (U : RowFrame) (J : Two Source) (K : Two Bool) (C : Four (Int × Enclosure)) (y ny : Word) :=
  let R := U.R
  let x := entries R.top U J K y ny
  save4 fun g =>
    let v := x.get g.1
    if R.top then Charges.price g.2 v.t v.f
    else Ledger.charge v.get g.2 R.top (at4 C g) (R.sw.delta g)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Two Source) : Field r c :=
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

def vertex (U : RowFrame) (J : Two Source) (K : Two Bool) (y ny : Word) :=
  let x := entries true U J K y ny
  save4 fun g => save2 fun a => Charges.net g.2 ((x.get g.1).get a)

def field {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Source) : Signed r c :=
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
    (J : Two Source) (b : Bool → Word) (t : Word) :=
  save2 fun i => field D I (b i) t J

end N18.Radial.Fast.ShortProduct.Banks
