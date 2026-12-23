import N18.Radial.ChartMidJetFrame

namespace N18.Radial.Fast.ShortProduct.ByRow

open Refine
open Joint (Material)

def stage (P : Values) (spread : Word) (top : Bool) (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :=
  let x := project P A.y
  let u := x.near ((Bolt.mul r (Fused.normal x)).sumB spread)
  let k := { F.first with route := Fused.scan x }
  let l := { F.next with route := Fused.scan u }
  let q := Edges.request l.route
  let j := DirectPath.hint q
  let i := DirectPath.index k.route
  let e := if flag then
    let d := motion P F y p u
    if top then Banks.ceiling F y p u d l q j
    else Banks.floor (JetCache.shape F y p u d) d l q j
  else
    let G := refresh F y p u
    fun a => Target.envelope G a.t a.s l q
  fun (a : Material) => Corners.mk (Compact.value a.origin k i A.z F.p.u) (e a.around)

def entries (V : Table) (top : Bool) (U : RowFrame) (J : Two Material) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := V.e
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => stage (V.axes.get a) V.spread top (U.frames.get a) (K.get a) A R.r z p
  save2 fun b => save2 fun a => C.get a (J.get b)

def totals (V : Table) (U : RowFrame) (J : Two Material) (K : Two Bool) (C : Four (Int × Enclosure)) (y ny : Word) :=
  let R := U.R
  let x := entries V R.top U J K y ny
  save4 fun g =>
    let v := x.get g.1
    if R.top then Charges.price g.2 v.t v.f
    else Ledger.charge v.get g.2 R.top (at4 C g) (R.sw.delta g)

def fields {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word) (top : Bool)
    (J : Two Material) : Field r c :=
  let N := cache fun i => Fused.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := RouteCache.prepare (f.row top ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      let V := table row
      let C := RouteCache.prepaid row.R
      cache fun k => totals V row J K C (D.x.get k) (N.get k)

def vertex (V : Table) (U : RowFrame) (J : Two Material) (K : Two Bool) (y ny : Word) :=
  let x := entries V true U J K y ny
  save4 fun g => save2 fun a => Charges.net g.2 ((x.get g.1).get a)

def field {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Material) : Signed r c :=
  let N := cache fun i => Fused.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      let V := table row
      cache fun k => vertex V row J K (D.x.get k) (N.get k)

def line {r : Fin 13 → Nat} {c : Nat} (D : Board r c) (I : Input)
    (J : Two Material) (b : Bool → Word) (t : Word) :=
  save2 fun i => field D I (b i) t J

end N18.Radial.Fast.ShortProduct.ByRow
