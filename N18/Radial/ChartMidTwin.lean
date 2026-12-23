import N18.Radial.ChartMidBlaze

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Twin
open Limb (Prepared resolve shrinkWeights)

variable {n : Nat}

def rim (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) : Cache 9 Int :=
  let a := shrinkWeights w
  let m := Direct.table r g
  cache fun i => resolve (Swift.average a m i 0) (fun _ =>
    doubleMean w.get (fun k s l b => Direct.slow r (cell g k s l b) i 0))

def pieces (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) (X : Matrix9) : Matrix9 :=
  let h := rim w g r
  cache fun i => cache fun j =>
    if j.val = 0 then h.get i else if i.val = 0 then h.get j else get9 X i j

def share (w : Cache n Int) (g : Grid n SamplePoint) (r p : Role) : Two Matrix9 :=
  let X := Direct.matrix w g r
  if r.range.scale == p.range.scale && r.range.offset == p.range.offset then
    ⟨X,pieces w g p X⟩
  else ⟨X,Direct.matrix w g p⟩

def tables (a b : Prepared) (x y : Knots n Circle)
    (w : Cache n Int) (roles : Four Role) : Four Matrix9 :=
  let g := Blaze.sampleGrid a b x y
  ⟨⟨Direct.matrix w g roles.t.t,Direct.matrix w g roles.t.f⟩,
    share w g roles.f.t roles.f.f⟩

end Twin

end N18.Radial.MidCalc
