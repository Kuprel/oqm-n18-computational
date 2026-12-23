import N18.Radial.ChartMidLimb

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Limb

structure Terms4 where
  a : Int64
  b : Int64
  c : Int64
  d : Int64

def compress (q : Track) : Terms4 :=
  ⟨ofInt q.pole,ofInt q.tangent,ofInt q.ring,ofInt q.tilt⟩

@[inline] def step (s t : Terms4) (x : Int64) : Terms4 :=
  ⟨plus (times s.a x) t.a,plus (times s.b x) t.b,
   plus (times s.c x) t.c,plus (times s.d x) t.d⟩

def trace (x : Int64) : List Terms4 → Int64 → Int64 → Terms4
  | [],_,_ => ⟨0,0,0,0⟩
  | s::l,u,v =>
    let y := times x v
    step s (trace x l v (minus (plus y y) u)) u

@[inline] def recover (q : Terms4) (fallback : Unit → Track) :=
  if small q.a && small q.b && small q.c && small q.d then
    Track.mk q.a.toInt q.b.toInt q.c.toInt q.d.toInt
  else fallback ()

structure Prepared where
  axis : Axis
  series : List Terms4

def prepare (a : Axis) : Prepared := ⟨a,a.data.map compress⟩

def feed (q : Prepared) (x : Int) :=
  let t := ofInt (clamp x)
  recover (trace t q.series 144115188075855872 t) (fun _ => sample q.axis.data x)

def Prepared.point (q : Prepared) (z h : Int) :=
  let p := feed q (q.axis.project z h)
  Channels.mk (p.atHeight true z) (p.atHeight false z)

def probe (a b : Prepared) (x y : Circle) : SamplePoint :=
  let t := product x.cos y.cos
  ⟨x,tones y.cos,a.point x.sin t,b.point x.sin t⟩

def sampleGrid {n : Nat} (a b : Prepared) (x y : Knots n Circle) : Grid n SamplePoint :=
  grid fun i s j r => probe a b (knot x i s) (knot y j r)

end Limb

end N18.Radial.MidCalc
