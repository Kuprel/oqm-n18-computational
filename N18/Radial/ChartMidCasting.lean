import N18.Radial.ChartMidDuplex
import N18.Radial.ChartMidJetFrame

namespace N18.Radial.Fast.ShortProduct.Couplet

open Refine

@[noinline] def stage (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) : Catalog → Shortcuts.Tile :=
  if flag then
    let x := ByRow.project P A.y
    let u := x.near ((Bolt.mul r (Fused.normal x)).sumB spread)
    let home := first F.first x A.z F.p.u
    let side := Shortcuts.second F.next u
    let d := ByRow.motion P F y p u
    fun a =>
      let B := side a.material.around
      ⟨home a,Fused.tensor d B (Shortcuts.bounds B F.B.z F.B.u)⟩
  else
    let raw := Joint.stage true F false A r y p
    fun a => Shortcuts.clip (raw a.material)

def vertex (W : ByRow.Table) (U : RowFrame) (J : Two Catalog) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let z := y.near W.e
  let p := ny.near W.e
  let C := save2 fun a => stage (W.axes.get a) W.spread (U.frames.get a) (K.get a) A R.r z p
  let x := save2 fun b => save2 fun a => C.get a (J.get b)
  save4 fun g => save2 fun a => Shortcuts.net g.2 ((x.get g.1).get a)

variable {r : Fin 13 → Nat} {c : Nat}

def field (D : Board r c) (A : Input) (b t : Word)
    (J : Two Catalog) : Signed r c :=
  let N := cache fun i => Fused.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let T := ByRow.table row
      let K := Sparse.flags row
      cache fun k => vertex T row J K (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct.Couplet
