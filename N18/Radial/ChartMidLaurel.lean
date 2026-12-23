import N18.Radial.ChartMidDiagonal
import N18.Radial.ChartMidCanopy

namespace N18.Radial.Fast.ShortProduct.Laurel

open Refine Radical

def motion (P : ByRow.Values) (F : Frame) (y p x : Word) :=
  let a := F.B.w.α
  let b := F.B.w.φ
  let m := Square.normal x
  let c := closer (P.w.subB (Bolt.mul P.q y)) m
  let t := closer (Bolt.mul P.s p) m
  let s := closer (P.q.subB (Bolt.mul P.w y)) m
  let i := Locked.Axis.mk (Bolt.mul c a) (Bolt.mul x.oppB P.aa) P.dzα P.z
  let j := Locked.Axis.mk (Bolt.mul t b)
    (Word.zero.subB (Bolt.mul (Bolt.mul P.r y) P.bb)) P.dzφ Word.zero
  let d := save2 fun v => ByRow.run (P.h.get v) s y
  Sparse.Motion.mk ⟨j,i⟩ d P.ddw


@[noinline] def stage (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) (J : Two Couplet.Catalog) : Two Shortcuts.Tile :=
  if flag then
    let x := ByRow.project P A.y
    let u := Radical.near x ((Bolt.mul r (Square.normal x)).sumB spread)
    let home := Canopy.first F.first x A.z F.p.u
    let side := Trunk.second F.next u
    let d := motion P F y p u
    let pay (a : Couplet.Catalog) : Shortcuts.Tile :=
      let B := side a.material.around
      ⟨home a,Cascade.tensor d B (Shortcuts.bounds B F.B.z F.B.u)⟩
    ⟨pay J.t,pay J.f⟩
  else
    let raw := Joint.stage true F false A r y p
    ⟨Shortcuts.clip (raw J.t.material),Shortcuts.clip (raw J.f.material)⟩

def vertex (W : ByRow.Table) (U : RowFrame) (J : Two Couplet.Catalog) (K : Two Bool) (y ny : Word) : Four (Two Int) :=
  let R := U.R
  let A := R.L.anchor y
  let z := Radical.near y W.e
  let p := Radical.near ny W.e
  let a := stage W.axes.t W.spread U.frames.t K.t A R.r z p J
  let b := stage W.axes.f W.spread U.frames.f K.f A R.r z p J
  ⟨Diagonal.pair a.t b.t,Diagonal.pair a.f b.f⟩

variable {r : Fin 13 → Nat} {c : Nat}

def field (D : Board r c) (A : Input) (b t : Word)
    (J : Two Couplet.Catalog) : Signed r c :=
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

end N18.Radial.Fast.ShortProduct.Laurel
