import N18.Radial.ChartMidDense

namespace N18.Radial.MidCalc
open N18.Radial.Fast


variable {n : Nat}

def symmetric9 (weights : Cache n Int) (p : Grid n Packed) : Matrix9 :=
  let lower : Matrix9 := cache fun i => cache fun j =>
    if j.val ≤ i.val then
      doubleMean weights.get (fun k s l b => gramEntry (cell p k s l b) i j)
    else 0
  cache fun i => cache fun j =>
    if j.val ≤ i.val then get9 lower i j else get9 lower j i

def Role.fast (r : Role) (w : Cache n Int) (p : Grid n SamplePoint) :=
  symmetric9 w (r.pack p)

structure Raster where
  axis : Two Axis
  keys : Cache 4097 Int
  values : Two (Cache 4097 Track)

def Raster.make (a b : Axis) (f : Nat → Int) : Raster :=
  let u := cache (n:=4097) fun i => f i.val
  let t := cache (fun i => sample a.data (u.get i))
  let s := cache (fun i => sample b.data (u.get i))
  ⟨save2 (fun k => if k then a else b),u,save2 (fun k => if k then t else s)⟩

def Raster.key (p : Raster) (i : Nat) :=
  if h : i < 4097 then p.keys.get ⟨i,h⟩ else 0

def Raster.read (p : Raster) (k : Bool) (i : Nat) :=
  if h : i < 4097 then (p.values.get k).get ⟨i,h⟩ else ⟨0,0,0,0⟩

/-- Materializing all corners once per pane avoids all trigonometry in
the radial sweeps. -/
structure Corners where
  ac : Cache 8 Int
  ad : Cache 8 Int
  bc : Cache 8 Int
  bd : Cache 8 Int

def vertex (a : Int) (p : Tones) : Cache 8 Int :=
  cache fun i => (Specimen.mk a p 0).get i.succ

def corners (r : Interval) (a b c d : Circle) : Corners :=
  let u := r.fraction a.sin
  let v := r.fraction b.sin
  let x := tones c.cos
  let y := tones d.cos
  ⟨vertex u x,vertex u y,vertex v x,vertex v y⟩

end N18.Radial.MidCalc
