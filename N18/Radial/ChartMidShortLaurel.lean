import N18.Radial.ChartMidShortShelf

namespace N18.Radial.Fast.ShortProduct.ShortLaurel

open Refine

@[noinline] def stage (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) (J : Two Rack.Catalog) : Two Shortcuts.Tile :=
  if flag then
    let x := ByRow.project P A.y
    let u := Radical.near x ((Bolt.mul r (Square.normal x)).sumB spread)
    let home := ShortShelf.first F.first x A.z F.p.u
    let side := Rack.second F.next u
    let d := Laurel.motion P F y p u
    let pay (a : Rack.Catalog) : Shortcuts.Tile :=
      let B := side a
      ⟨home a.base,Cascade.tensor d B (Shortcuts.bounds B F.B.z F.B.u)⟩
    ⟨pay J.t,pay J.f⟩
  else
    let raw := Joint.stage true F false A r y p
    ⟨Shortcuts.clip (raw J.t.base.material),Shortcuts.clip (raw J.f.base.material)⟩

def vertex (W : ByRow.Table) (U : RowFrame) (J : Two Rack.Catalog) (K : Two Bool) (y ny : Word) : Four (Two Int) :=
  let R := U.R
  let A := R.L.anchor y
  let z := Radical.near y W.e
  let p := Radical.near ny W.e
  let a := stage W.axes.t W.spread U.frames.t K.t A R.r z p J
  let b := stage W.axes.f W.spread U.frames.f K.f A R.r z p J
  ⟨Diagonal.pair a.t b.t,Diagonal.pair a.f b.f⟩

variable {r : Fin 13 → Nat} {c : Nat}

def field (D : Board r c) (A : Input) (b t : Word)
    (J : Two Rack.Catalog) : Signed r c :=
  let N := cache fun i => Square.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let T := ByRow.table row
      let K := Sparse.flags row
      cache fun k => vertex T row J K (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct.ShortLaurel
