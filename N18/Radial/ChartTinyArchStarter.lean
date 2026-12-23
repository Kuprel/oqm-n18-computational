import N18.Radial.ChartTinyArchPaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Starter

def pieces (n m : ℕ) (a b : ℚ) : List Fence :=
  let y (i : ℕ) := a + i*(b-a)/m
  (List.range m).map fun i => ⟨y i,y (i+1),n⟩

def start : Range := ⟨68/1000,7/100,999997/1000000,1999999/2000000,true⟩

def road (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces n h 0 (1/500) ++ pieces n (3*h) (1/500) (9/100) ++
      pieces 1 (2*h) (9/100) (3/10) ++ pieces 1 h (3/10) 1
    else pieces n (2*h) 0 (3/40) ++ pieces 1 (2*h) (3/40) 1
  else
    pieces n h 0 (1/500) ++ pieces 1 h (1/500) (3/100) ++
      pieces 1 h (3/100) B.span

def warm : Values :=
  let a : Array ℤ := #[15964649815,15887062651,15470137511,252873344949,256272961131,254381730044,203556838002,204409486994,200734111346,363687754067,364067378522,362003504991,24502455466,24411255678,24270969767,461798017088,466336897078,462890552667,457258202877,459484832837,457158186899,280917480954,281093708842,280429439496,1000000000000,999833466845,999349699248,143248378948,143803507285,141200624550,55951926467,56072831767,55032476626,31261447621,31320302996,30749515119,27447910666,27513242800,27137582741,60255934011,60319642347,60255134191,39535943506,39524837328,39530948002,30182328906,30181908105,30180892177,1913668666,1913668666,1913668666,382824,382824,382824,382826,382826,382826,382824,382824,382824,382824,382824,382824,382824,382824,382824]
  create fun i => toQ (a[3*i.1.val+i.2.2.val]?.getD 1)

def verify := start.check (road 3 36) 18 1 warm

end Starter

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
