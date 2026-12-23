import N18.Radial.ChartMidBare

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Blaze
open Limb (Prepared Terms4 ofInt recover)

@[inline] def term (s u t : Int64) : Int64 :=
  if s == (0:UInt64).toInt64 then t else Swift.plus (Swift.times s u) t

def trace (x : Int64) : List Terms4 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Terms4
  | [],_,_,a,b,c,d => ⟨a,b,c,d⟩
  | s::l,u,v,a,b,c,d =>
    let y := Swift.times x v
    trace x l v (Swift.minus (Swift.plus y y) u)
      (term s.a u a) (term s.b u b) (term s.c u c) (term s.d u d)

def feed (q : Prepared) (x : Int) :=
  let t := ofInt (clamp x)
  recover (trace t q.series 144115188075855872 t (0:UInt64).toInt64 (0:UInt64).toInt64
    (0:UInt64).toInt64 (0:UInt64).toInt64) (fun _ => sample q.axis.data x)

def point (q : Prepared) (z h : Int) :=
  let p := feed q (q.axis.project z h)
  Channels.mk (p.atHeight true z) (p.atHeight false z)

def probe (a b : Prepared) (x y : Circle) : SamplePoint :=
  let t := product x.cos y.cos
  ⟨x,tones y.cos,point a x.sin t,point b x.sin t⟩

def sampleGrid {n : Nat} (a b : Prepared) (x y : Knots n Circle) : Grid n SamplePoint :=
  grid fun i s j r => probe a b (knot x i s) (knot y j r)

variable {n : Nat}

def tables (a b : Prepared) (x y : Knots n Circle)
    (w : Cache n Int) (roles : Four Role) : Four Matrix9 :=
  let g := sampleGrid a b x y
  save4 (fun p => Direct.matrix w g (at4 roles p))

end Blaze

end N18.Radial.MidCalc
