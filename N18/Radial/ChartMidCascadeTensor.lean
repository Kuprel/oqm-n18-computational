import N18.Radial.ChartMidCascade

namespace N18.Radial.Fast.ShortProduct.Cascade

open Refine

def planar (d : @& Locked.Axis) (x xx v w : @& Word) :=
  let m := chain xx d.dx x d.ddx
  let n := triple w d.dz d.dx
  (twice m n).sumB (Bolt.mul v d.ddz)

def polar (d : @& Sparse.Shift) (w : Bool) (B P : @& Partials) :=
  let m := chain P.xx d.dx P.x d.ddx
  let n := Bolt.mul (pair (if w then P.wx else P.cx) d.dp B.x d.du) d.dx
  let a := Bolt.mul B.v d.ddu
  let b := triple (if w then B.w else B.c) d.dp d.du
  (twice m n).sumB (twice a b)

def tensor (d : @& Sparse.Motion) (B : @& Triple Partials) (P : @& Partials) : Four Word :=
  let x := planar d.planar.t P.x P.xx B.lat.v B.lat.x
  let y := planar d.planar.f P.x P.xx B.lat.v B.lat.x
  let u := Fused.acc (polar d.polar.t true B.axis P) P.w d.ddw
  let v := polar d.polar.f false B.axis P
  ⟨⟨x,y⟩,⟨u,v⟩⟩

end N18.Radial.Fast.ShortProduct.Cascade
