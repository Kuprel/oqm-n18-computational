import N18.Radial.ChartMidJetJoint

namespace N18.Radial.Fast.ShortProduct.ByRow

open Refine

structure Polar where
  speed : Word
  bias : Word
  slope : Word
  dp : Word
  du : Word
  ddu : Word

def polar (F : Frame) (v : Bool) :=
  let k := (false,v)
  let B := F.B
  Polar.mk (F.v k) (Bolt.mul (F.u k k) B.z) (Bolt.mul (F.h k k) B.l)
    (if v then F.dw k else B.w.c) (F.du k) (F.u k k)

def run (P : Polar) (s y : Word) : Sparse.Shift :=
  ⟨Bolt.mul s P.speed,Fused.acc P.bias P.slope y,P.dp,P.du,P.ddu⟩

/-- Only the argument of the trigonometric table varies by longitude.
    Cache both projection coefficients and all fixed derivative terms. -/
structure Values where
  ax : Word
  ay : Word
  w : Word
  q : Word
  r : Word
  s : Word
  aa : Word
  bb : Word
  dzα : Word
  dzφ : Word
  z : Word
  h : Two Polar
  ddw : Word

def ready (F : Frame) (L : Line) :=
  let B := F.B
  let a := B.w.α
  let b := B.w.φ
  let aa := Bolt.mul a a
  let bb := Bolt.mul b b
  Values.mk (Bolt.mul F.p.u L.z) (Bolt.mul F.p.H L.l)
    (Bolt.mul B.u B.l) (Bolt.mul B.H B.z) (Bolt.mul B.H B.l)
    (Bolt.mul B.H.oppB B.l) aa bb (F.dz (true,false)) (F.dz (true,true)) (Bolt.mul B.z.oppB aa)
    (save2 (polar F)) (F.w (false,true) (false,true))

def motion (P : Values) (F : Frame) (y p x : Word) :=
  let a := F.B.w.α
  let b := F.B.w.φ
  let m := Fused.normal x
  let c := (P.w.subB (Bolt.mul P.q y)).closer m
  let t := (Bolt.mul P.s p).closer m
  let s := (P.q.subB (Bolt.mul P.w y)).closer m
  let i := Locked.Axis.mk (Bolt.mul c a) (Bolt.mul x.oppB P.aa) P.dzα P.z
  let j := Locked.Axis.mk (Bolt.mul t b)
    (Word.zero.subB (Bolt.mul (Bolt.mul P.r y) P.bb)) P.dzφ Word.zero
  let d := save2 fun v => run (P.h.get v) s y
  Sparse.Motion.mk ⟨j,i⟩ d P.ddw

def project (P : Values) (y : Word) :=
  (Fused.acc P.ax P.ay y).intersect Word.one.sym

structure Table where
  axes : Two Values
  spread : Word
  e : Word

def table (U : RowFrame) : Table :=
  ⟨save2 fun a => ready (U.frames.get a) U.R.L,
    (Bolt.mul U.R.r U.R.r).half,Word.point U.R.W.φ.b⟩

end N18.Radial.Fast.ShortProduct.ByRow
