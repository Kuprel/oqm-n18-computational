import N18.Radial.ChartNorthCompute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Mesh Chart.Series Chart.Lattice


def baseLine (i : ℕ) : Fast.Cache 13 Fast.Word :=
  let a := Fast.Word.encode (Fixed.Interval.ratio (157*i) 100000000)
  Fast.cache (fun _ => a)

theorem baseLine_ok (i : ℕ) (j : Fin 13) :
    ((baseLine i).get j).interval.Holds (157/100*rad i) := by
  simp only [baseLine,Fast.cache_ok,Fast.Word.encode_ok]
  have h := Fixed.Interval.ratio_ok (157*(i:ℤ)) (by decide : (0:ℤ)<100000000)
  push_cast at h
  rwa [show 157/100*rad i = 157*(i:ℝ)/100000000 by unfold rad; ring]

variable {B : Block} {u : Cell} {n : ℕ}

def check (B : Block) (u : Cell) (s depth : ℕ) (V : Fast.Sheet (n+1)) :=
  verify (compute (design s) (Batch.outerEngine.formula B) (Fixed.Series.stride B) u)
    (baseLine u.bias.1) V (outerRates u.bias.1 u.bias.2) depth

theorem check_ok {s depth : ℕ} {V : Fast.Sheet (n+1)} (hs : 0 < s)
    (hl : Fixed.Series.limits B = true) (h : check B u s depth V = true) : Closed B u :=
  ⟨hl,s,n,depth,_,baseLine u.bias.1,V,hs,compute_ok _ _ _ _,baseLine_ok _,h⟩

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
