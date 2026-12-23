import N18.Radial.ChartTinyCoastTask
import N18.Radial.ChartTinyPilot

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

namespace Gulf

def guide (l u r : ℚ) : Guide :=
  ⟨(1-u/(7/100))/(107/100),(1-l/(7/100))/(93/100),1-u,l,r⟩

def weights (x y : ℚ) : Vector :=
  ![x,44/100,y,1,1,1,1,1,1,
     28/100,30/100,1,1,1,1,1,14/1000,1/10000000,
     1/10000000,1/10000000,1/10000000,1/10000000]

def task (l u r x y : ℚ) : Job :=
  ⟨guide l u r,Coast.cells,14,Wing.unit,weights x y⟩

def caseCheck (l u r x y : ℚ) := pilot l u (task l u r x y)

theorem paid_case {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hp' : 53/100 ≤ p)
    {l u r x y : ℚ} (h : caseCheck l u r x y = true)
    (hc : bias p ∈ Icc (l:ℝ) u) (hb : 1-(r:ℝ)^2/2 ≤ t)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E :=
  paid_pilot hp hq ht hp' (J := task l u r x y) h hc hb he

end Gulf
end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
