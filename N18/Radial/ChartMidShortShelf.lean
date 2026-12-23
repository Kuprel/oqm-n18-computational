import N18.Radial.ChartMidRackField
import N18.Radial.ChartMidShortHorner

namespace N18.Radial.Fast.ShortProduct.ShortShelf

open Refine

def direct (l : Lookup) (neg : Bool) (x z u : Word) :=
  let r := Thunk.mk fun _ => Fused.path 11 x
  let k := Trunk.locate x
  ShortHorner.value l neg r k z u

def first (l : Lookup) (x z u : Word) :=
  if 0 ≤ x.a then direct l false x z u
  else if x.b ≤ 0 then direct l true x.oppB z u
  else
    let v := { l with route := Fused.scan x }
    fun a => Compact.value a.material.origin v (DirectPath.index v.route) z u

@[noinline] def stage (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) (J : Two Rack.Catalog) : Two Retail.Piece :=
  if flag then
    let x := ByRow.project P A.y
    let u := Radical.near x ((Bolt.mul r (Square.normal x)).sumB spread)
    let home := first F.first x A.z F.p.u
    let side := Rack.second F.next u
    let d := Laurel.motion P F y p u
    let pay (a : Rack.Catalog) : Retail.Piece :=
      let B := side a
      let V := Fused.bounds B F.B.z F.B.u
      ⟨home a.base,V.v,Cascade.tensor d B V⟩
    ⟨pay J.t,pay J.f⟩
  else
    let raw := Joint.stage true F false A r y p
    ⟨Retail.clip (raw J.t.base.material),Retail.clip (raw J.f.base.material)⟩

def vertex (W : ByRow.Table) (U : RowFrame) (J : Two Rack.Catalog) (K : Two Bool) (y ny : Word) : Four Int :=
  let R := U.R
  let A := R.L.anchor y
  let z := Radical.near y W.e
  let p := Radical.near ny W.e
  let a := stage W.axes.t W.spread U.frames.t K.t A R.r z p J
  let b := stage W.axes.f W.spread U.frames.f K.f A R.r z p J
  ⟨Shop.both a.t b.t,Shop.both a.f b.f⟩

variable {r : Fin 13 → Nat} {c : Nat}

def fields (D : Board r c) (A : Input) (b t : Word)
    (J : Two Rack.Catalog) : Field r c :=
  let N := cache fun i => Square.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row true ((l.get j).line b t) w).freeze
      let T := ByRow.table row
      let K := Sparse.flags row
      cache fun k => vertex T row J K (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct.ShortShelf
