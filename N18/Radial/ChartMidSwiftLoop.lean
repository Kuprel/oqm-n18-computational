import N18.Radial.ChartMidSwift

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Swift
open Limb (Terms4 Prepared ofInt recover Point shrinkWeights shrinkGrid resolve)

@[inline] def step (s t : Terms4) (x : Int64) : Terms4 :=
  ⟨plus (times s.a x) t.a,plus (times s.b x) t.b,
   plus (times s.c x) t.c,plus (times s.d x) t.d⟩

def trace (x : Int64) : List Terms4 → Int64 → Int64 → Terms4
  | [],_,_ => ⟨0,0,0,0⟩
  | s::l,u,v =>
    let y := times x v
    step s (trace x l v (minus (plus y y) u)) u

def feed (q : Prepared) (x : Int) :=
  let t := ofInt (clamp x)
  recover (trace t q.series 144115188075855872 t) (fun _ => sample q.axis.data x)

def point (q : Prepared) (z h : Int) :=
  let p := feed q (q.axis.project z h)
  Channels.mk (p.atHeight true z) (p.atHeight false z)

def probe (a b : Prepared) (x y : Circle) : SamplePoint :=
  let t := product x.cos y.cos
  ⟨x,tones y.cos,point a x.sin t,point b x.sin t⟩

def sampleGrid {n : Nat} (a b : Prepared) (x y : Knots n Circle) : Grid n SamplePoint :=
  grid fun i s j r => probe a b (knot x i s) (knot y j r)

variable {n : Nat}

@[inline] def sum (f : Fin n → Int64) :=
  Fin.foldl n (fun a i => plus a (f i)) 0

@[inline] def mean (w : Cache n Int64) (f : Fin n → Bool → Int64) :=
  sum fun i => times (w.get i) (plus (f i true) (f i false))

@[inline] def integrand (z : Point) (i j : Fin 9) :=
  times (times (z.coords.get i) (z.coords.get j)) z.cos

def average (w : Cache n Int64) (m : Grid n Point) (i j : Fin 9) :=
  mean w (fun u s => mean w (fun v t => integrand (cell m u s v t) i j))

def matrix (w : Cache n Int) (p : Grid n Packed) : Matrix9 :=
  let a := shrinkWeights w
  let m := shrinkGrid p
  let lower : Matrix9 := cache fun i => cache fun j =>
    if j.val ≤ i.val then
      resolve (average a m i j) (fun _ =>
        doubleMean w.get (fun k s l b => gramEntry (cell p k s l b) i j))
    else 0
  cache fun i => cache fun j =>
    if j.val ≤ i.val then get9 lower i j else get9 lower j i

def tables (a b : Prepared) (x y : Knots n Circle)
    (w : Cache n Int) (roles : Four Role) : Four Matrix9 :=
  let g := sampleGrid a b x y
  save4 (fun p => matrix w ((at4 roles p).pack g))


end Swift

end N18.Radial.MidCalc
