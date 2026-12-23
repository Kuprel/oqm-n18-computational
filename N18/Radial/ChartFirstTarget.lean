import N18.Radial.ChartFirstCharges

namespace N18.Radial.Fast.ShortProduct.Target

open Refine

@[inline] def product (v w : Word) :=
  if w.isZero then Word.zero else mul v w

def speed (G : Geometry) (P : Partials) (i : Pair) :=
  (product P.c (G.dc i)).add (product P.w (G.dw i))

def tilt (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :=
  (((product P.cx (G.dc i)).add (product P.wx (G.dw i))).add (product B.lat.x (G.dz i))).add
    (product B.axis.x (G.du i))

def arc (G : Geometry) (P : Partials) (v : Vector) (m : Matrix) (i : Pair) :=
  let a := product P.v (m i i)
  let w := v i
  if w.isZero then a else
    let u := mul (speed G P i) w
    (a.add u).add u

def coeff (G : Geometry) (B : Triple Partials) (P : Partials) (i : Pair) :=
  let d := G.dx i
  let x := (mul (mul P.xx d) d).add (mul P.x (G.ddx i i))
  let y := mul (tilt G B P i) d
  let z := (((x.add y).add y).add (arc G B.lat G.dz G.ddz i)).add
    (arc G B.axis G.du G.ddu i)
  z.add (product P.w (G.ddw i i))

def envelope (G : Geometry) (A : Triple Library) (P : Triple Edges.Shelf) (l : Lookup)
    (p : Edges.Request) :=
  let B := sample A P l p
  let V := bounds B G.z G.u
  let d := save4 (coeff G B V)
  Enclosure.mk V.v (G.grad B V) (diagWith d (G.hess B V))

def totals (U : RowFrame) (J : Edges.Store) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let S := samples U y ny
  let p := save2 fun a => Edges.request (S.get a).nearVertex.route
  let x := save2 fun b =>
    let t := R.sw.source b
    save2 fun a =>
      let M := S.get a
      Corners.mk (value t M.atVertex A.z M.u) (envelope M.g t (J.get b) M.nearVertex (p.get a))
  save4 fun g =>
    let v := x.get g.1
    if R.top then Charges.price g.2 v.t v.f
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



end N18.Radial.Fast.ShortProduct.Target

namespace N18.Radial.Fast.PriceRows.Prepared

open Refine

variable {n k : Nat} {r : Fin 13 → Nat}

def atPoint (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : Nat)
    (gamma : Word) (fits : Int → Bool) :=
  let X := ShortProduct.Charges.field D I c t J
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := ByRule.collect Z (Direct.assign (table P))
  let V := if dual then Cap.prices B U M W q else B.prices U M q
  V.passes V && fits (debit B V)


end N18.Radial.Fast.PriceRows.Prepared
