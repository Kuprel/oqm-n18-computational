import N18.Radial.ChartMidTrunk

namespace N18.Radial.Fast.ShortProduct.Trunk

open Refine Radical

def direct (l : Lookup) (neg : Bool) (x z u : Word) :=
  let r := Thunk.mk fun _ => Fused.path 11 x
  let k := locate x
  Couplet.value l neg r k z u

def first (l : Lookup) (x z u : Word) :=
  if 0 ≤ x.a then direct l false x z u
  else if x.b ≤ 0 then direct l true x.oppB z u
  else
    let v := { l with route := Fused.scan x }
    fun a => Compact.value a.material.origin v (DirectPath.index v.route) z u

def interval (l : Lookup) (neg : Bool) (x : Word) :=
  let r := Thunk.mk fun _ => Fused.path 11 x
  let e := fork x
  Shortcuts.adjacent l neg r e

def second (l : Lookup) (x : Word) :=
  if 0 ≤ x.a then interval l false x
  else if x.b ≤ 0 then interval l true x.oppB
  else
    let v := { l with route := Fused.scan x }
    let q := Edges.request v.route
    let e := DirectPath.hint q
    fun a => Banks.sample a v q e

@[noinline] def stage (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) : Couplet.Catalog → Shortcuts.Tile :=
  if flag then
    let x := ByRow.project P A.y
    let u := Radical.near x ((Bolt.mul r (Radical.normal x)).sumB spread)
    let home := first F.first x A.z F.p.u
    let side := second F.next u
    let d := Radical.motion P F y p u
    fun a =>
      let B := side a.material.around
      ⟨home a,Fused.tensor d B (Shortcuts.bounds B F.B.z F.B.u)⟩
  else
    let raw := Joint.stage true F false A r y p
    fun a => Shortcuts.clip (raw a.material)

def vertex (W : ByRow.Table) (U : RowFrame) (J : Two Couplet.Catalog) (K : Two Bool) (y ny : Word) : Four (Two Int) :=
  let R := U.R
  let A := R.L.anchor y
  let z := Radical.near y W.e
  let p := Radical.near ny W.e
  let C := save2 fun a => stage (W.axes.get a) W.spread (U.frames.get a) (K.get a) A R.r z p
  ⟨Radical.pair (C.t J.t) (C.f J.t),Radical.pair (C.t J.f) (C.f J.f)⟩

variable {r : Fin 13 → Nat} {c : Nat}

def field (D : Board r c) (A : Input) (b t : Word)
    (J : Two Couplet.Catalog) : Signed r c :=
  let N := cache fun i => Radical.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let T := ByRow.table row
      let K := Sparse.flags row
      cache fun k => vertex T row J K (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct.Trunk
