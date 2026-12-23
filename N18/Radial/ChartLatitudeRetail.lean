import N18.Radial.ChartMidLaurel

namespace N18.Radial.Fast.ShortProduct.Retail

open Refine

structure Piece where
  spot : Word
  value : Word
  diag : Four Word

def clip (v : Corners) : Piece := ⟨v.v,v.e.v,precalc v.e.h⟩

def active (s : Bool) (p : Piece) : Pair → Int :=
  if Charges.upper s p.value < 0 then fun _ => 0 else
  if Charges.lower s p.value < 0 then fun i => min (Charges.lower s (at4 p.diag i)) 0 else
    fun i => Charges.lower s (at4 p.diag i)

def price (s : Bool) (x y : Piece) :=
  let a := active s x
  let b := active s y
  let fee := up (sum4 fun i => max 0 (-(a i + b i))) 8
  max 0 (Charges.upper s x.spot) + max 0 (Charges.upper s y.spot) + fee

@[noinline] def stage (P : ByRow.Values) (spread : Word) (F : Frame)
    (flag : Bool) (A : Anchor) (r y p : Word) : Couplet.Catalog → Piece :=
  if flag then
    let x := ByRow.project P A.y
    let u := Radical.near x ((Bolt.mul r (Square.normal x)).sumB spread)
    let home := Canopy.first F.first x A.z F.p.u
    let side := Trunk.second F.next u
    let d := Laurel.motion P F y p u
    fun a =>
      let B := side a.material.around
      let V := Fused.bounds B F.B.z F.B.u
      ⟨home a,V.v,Cascade.tensor d B V⟩
  else
    let raw := Joint.stage true F false A r y p
    fun a => clip (raw a.material)

def vertex (W : ByRow.Table) (U : RowFrame) (J : Two Couplet.Catalog) (K : Two Bool) (y ny : Word) :=
  let R := U.R
  let A := R.L.anchor y
  let z := y.near W.e
  let p := ny.near W.e
  let C := save2 fun a => stage (W.axes.get a) W.spread (U.frames.get a) (K.get a) A R.r z p
  let x := save2 fun b => save2 fun a => C.get a (J.get b)
  save4 fun g => price g.2 (x.get g.1).t (x.get g.1).f

variable {r : Fin 13 → Nat} {c : Nat}

def fields (D : Board r c) (A : Input) (b t : Word)
    (J : Two Couplet.Catalog) : Field r c :=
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

end N18.Radial.Fast.ShortProduct.Retail
