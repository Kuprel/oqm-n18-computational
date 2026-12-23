import N18.Radial.ChartMidSwiftLoop

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Direct
open Limb (Point ofInt shrinkWeights resolve Prepared)

variable {n : Nat}

def vector (p : Specimen) : Cache 9 Int64 :=
  let z := ofInt p.demand
  let a := ofInt (unit-p.f)
  let b := ofInt p.f
  let c := ofInt unit
  let d := ofInt p.p.first
  let e := ofInt p.p.second
  let f := ofInt p.p.fourth
  ⟨#[z, Swift.times a c,Swift.times a d,Swift.times a e,Swift.times a f,
         Swift.times b c,Swift.times b d,Swift.times b e,Swift.times b f],rfl⟩

def sample (r : Role) (p : SamplePoint) : Point := ⟨ofInt p.lat.cos,vector (r.entry p)⟩

def table (r : Role) (g : Grid n SamplePoint) : Grid n Point :=
  grid fun i s j b => sample r (cell g i s j b)

def slow (r : Role) (p : SamplePoint) (i j : Fin 9) :=
  gramEntry (p.lat.cos,(r.entry p).save) i j

def matrix (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) : Matrix9 :=
  let a := shrinkWeights w
  let m := table r g
  let lower : Matrix9 := cache fun i => cache fun j =>
    if j.val ≤ i.val then
      resolve (Swift.average a m i j) (fun _ =>
        doubleMean w.get (fun k s l b => slow r (cell g k s l b) i j))
    else 0
  cache fun i => cache fun j =>
    if j.val ≤ i.val then get9 lower i j else get9 lower j i

def tables (a b : Prepared) (x y : Knots n Circle)
    (w : Cache n Int) (roles : Four Role) : Four Matrix9 :=
  let g := Swift.sampleGrid a b x y
  save4 (fun p => matrix w g (at4 roles p))

end Direct

end N18.Radial.MidCalc
