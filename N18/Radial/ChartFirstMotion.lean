import N18.Radial.ChartFirstTarget

namespace N18.Radial.Fast.ShortProduct.Sparse

open Refine

/-- Read the structural zeroes at the latitude before using the separated axes. -/
def spatial (F : Frame) (j : Bool) :=
  let i := (true,j)
  (F.v i).isZero && (F.h i i).isZero && (F.u i i).isZero && (F.w i i).isZero &&
    (F.dw i).isZero && (F.du i).isZero

def check (F : Frame) :=
  spatial F false && spatial F true &&
    (F.dw (false,false)).isZero && (F.w (false,false) (false,false)).isZero &&
    (F.dz (false,true)).isZero && (F.dz (false,false)).isZero

structure Shift where
  dx : Word
  ddx : Word
  dp : Word
  du : Word
  ddu : Word

structure Motion where
  planar : Two Locked.Axis
  polar : Two Shift
  ddw : Word

/-- The parameters do not enter the spatial derivatives. Conversely the
two spatial coordinates are fixed in the bias and tilt directions. -/
def motion (F : Frame) (y p x : Word) :=
  let B := F.B
  let a := B.w.α
  let b := B.w.φ
  let m := normal x
  let w := mul B.u B.l
  let q := mul B.H B.z
  let r := mul B.H B.l
  let c := (w.sub (mul q y)).closer m
  let t := (mul (mul B.H.opp B.l) p).closer m
  let s := (q.sub (mul w y)).closer m
  let aa := mul a a
  let i := Locked.Axis.mk (mul c a) (mul x.opp aa) (F.dz (true,false)) (mul B.z.opp aa)
  let j := Locked.Axis.mk (mul t b) (Word.zero.sub (mul (mul r y) (mul b b)))
    (F.dz (true,true)) Word.zero
  let d := save2 fun v =>
    let k := (false,v)
    let dx := mul s (F.v k)
    let ddx := (mul (F.u k k) B.z).add (mul (mul (F.h k k) B.l) y)
    Shift.mk dx ddx (if v then F.dw k else B.w.c) (F.du k) (F.u k k)
  Motion.mk ⟨j,i⟩ d (F.w (false,true) (false,true))

def bend (d : Shift) (w : Bool) (B : Partials) (P : Partials) :=
  let m := (mul (mul P.xx d.dx) d.dx).add (mul P.x d.ddx)
  let n := mul ((mul (if w then P.wx else P.cx) d.dp).add (mul B.x d.du)) d.dx
  let a := mul B.v d.ddu
  let b := mul (mul (if w then B.w else B.c) d.dp) d.du
  ((m.add n).add n).add ((a.add b).add b)

def tensor (d : Motion) (B : Triple Partials) (P : Partials) : Four Word :=
  let f := save2 fun j => Static.bend (d.planar.get j) P.x P.xx B.lat.v B.lat.x
  let u := (bend d.polar.t true B.axis P).add (mul P.w d.ddw)
  let v := bend d.polar.f false B.axis P
  ⟨f,⟨u,v⟩⟩

end N18.Radial.Fast.ShortProduct.Sparse
