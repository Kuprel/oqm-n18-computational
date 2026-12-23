import N18.Radial.ChartMidLeafPath

namespace N18.Radial.Fast.ShortProduct.Shortcuts

open Refine

structure Tile where
  point : Word
  diag : Four Word

def clip (v : Corners) : Tile := ⟨v.v,precalc v.e.h⟩

def net (s : Bool) (v : Tile) :=
  let fee := up (sum4 fun i => max 0 (Charges.upper s (at4 v.diag i))) 8
  Charges.lower s v.point - fee

/-- Only the five components used by the diagonal tensor are evaluated. -/
def bounds (B : Triple Partials) (z u : Word) :=
  let f := Fused.hull B z u
  Partials.mk Word.zero (f Partials.x) (f Partials.xx) Word.zero
    (f Partials.cx) (f Partials.w) (f Partials.wx)

@[noinline] def stage (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :
    Joint.Material → Tile :=
  if flag then
    let x := Fused.project A F.p
    let u := Fused.nearbyX x r
    let home := first F.first x A.z F.p.u
    let side := second F.next u
    let d := Fused.motion F y p u
    fun a =>
      let B := side a.around
      ⟨home a.origin,Fused.tensor d B (bounds B F.B.z F.B.u)⟩
  else
    let raw := Joint.stage true F false A r y p
    fun a => clip (raw a)

def vertex (U : RowFrame) (J : Two Joint.Material) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let e := Word.point R.W.φ.b
  let z := y.near e
  let p := ny.near e
  let C := save2 fun a => stage (U.frames.get a) (K.get a) A R.r z p
  let x := save2 fun b => save2 fun a => C.get a (J.get b)
  save4 fun g => save2 fun a => net g.2 ((x.get g.1).get a)

variable {r : Fin 13 → Nat} {c : Nat}

def field (D : Board r c) (A : Input) (b t : Word)
    (J : Two Joint.Material) : Signed r c :=
  let N := cache fun i => Fused.normal (D.x.get i)
  keep fun i =>
    let f := A.sweeps.get i
    let w := A.sizes.get i
    let l := D.table.get i
    cache fun j =>
      let row := (f.row false ((l.get j).line b t) w).freeze
      let K := Sparse.flags row
      cache fun k => vertex row J K (D.x.get k) (N.get k)

end N18.Radial.Fast.ShortProduct.Shortcuts
