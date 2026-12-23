import N18.Radial.ChartMidOrbit

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Stripe
open Limb (ofInt Point Prepared shrinkWeights resolve)
variable {n : Nat}

/-- Precompute quantities depending only on the latitude or only on the longitude. -/
structure Row where
  x : Circle
  c : Int64
  a : Int
  b : Int

def row (a b : Prepared) (x : Circle) :=
  Row.mk x (ofInt x.cos) (product a.axis.axial x.sin) (product b.axis.axial x.sin)

structure Column where
  y : Circle
  p : Tones
  d : Int64
  e : Int64
  f : Int64

def column (y : Circle) :=
  let p := tones y.cos
  Column.mk y p (ofInt p.first) (ofInt p.second) (ofInt p.fourth)

def rows (a b : Prepared) (x : Knots n Circle) := knots fun i s => row a b (knot x i s)
def columns (y : Knots n Circle) := knots fun i s => column (knot y i s)

def channels (a : Prepared) (z q h : Int) :=
  let v := Blaze.feed a (clamp (q + product a.axis.side h))
  Channels.mk (v.atHeight true z) (v.atHeight false z)

def probe (a b : Prepared) (x : Row) (y : Column) :=
  let t := product x.x.cos y.y.cos
  SamplePoint.mk x.x y.p (channels a x.x.sin x.a t) (channels b x.x.sin x.b t)

def sampleGrid (a b : Prepared) (x : Knots n Row) (y : Knots n Column) : Grid n SamplePoint :=
  grid fun i s j r => probe a b (knot x i s) (knot y j r)

def weights (r : Role) (x : Row) :=
  let f := r.range.fraction x.x.sin
  Two.mk (ofInt (unit-f)) (ofInt f)

def point (r : Role) (p : SamplePoint) (c : Int64) (x : Two Int64) (y : Column) : Point :=
  let z := ofInt (combineBoth r.straight r.positive r.takeA r.takeB p.a p.b)
  let a := x.t
  let b := x.f
  let u := ofInt unit
  ⟨c,⟨#[z, Swift.times a u,Swift.times a y.d,Swift.times a y.e,Swift.times a y.f,
          Swift.times b u,Swift.times b y.d,Swift.times b y.e,Swift.times b y.f],rfl⟩⟩

def table (x : Knots n Row) (y : Knots n Column) (r : Role) (g : Grid n SamplePoint) :=
  let h := knots fun i s => weights r (knot x i s)
  grid fun i s j b => point r (cell g i s j b) (knot x i s).c (knot h i s) (knot y j b)

def matrix (x : Knots n Row) (y : Knots n Column) (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) : Matrix9 :=
  let a := shrinkWeights w
  let m := table x y r g
  let lower : Matrix9 := cache fun i => cache fun j =>
    if j.val ≤ i.val then
      resolve (Swift.average a m i j) (fun _ =>
        doubleMean w.get (fun k s l b => Direct.slow r (cell g k s l b) i j))
    else 0
  cache fun i => cache fun j =>
    if j.val ≤ i.val then get9 lower i j else get9 lower j i

def rim (x : Knots n Row) (y : Knots n Column) (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) : Cache 9 Int :=
  let a := shrinkWeights w
  let m := table x y r g
  cache fun i => resolve (Swift.average a m i 0) (fun _ =>
    doubleMean w.get (fun k s l b => Direct.slow r (cell g k s l b) i 0))

def pieces (x : Knots n Row) (y : Knots n Column) (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) (X : Matrix9) : Matrix9 :=
  let h := rim x y w g r
  cache fun i => cache fun j =>
    if j.val = 0 then h.get i else if i.val = 0 then h.get j else get9 X i j

def share (x : Knots n Row) (y : Knots n Column) (w : Cache n Int) (g : Grid n SamplePoint) (r p : Role) : Two Matrix9 :=
  let X := matrix x y w g r
  if r.range.scale == p.range.scale && r.range.offset == p.range.offset then
    ⟨X,pieces x y w g p X⟩
  else ⟨X,matrix x y w g p⟩

def tables (a b : Prepared) (s t : Knots n Circle)
    (w : Cache n Int) (roles : Four Role) : Four Matrix9 :=
  let x := rows a b s
  let y := columns t
  let g := sampleGrid a b x y
  ⟨⟨matrix x y w g roles.t.t,matrix x y w g roles.t.f⟩,
    share x y w g roles.f.t roles.f.f⟩

end Stripe

end N18.Radial.MidCalc
