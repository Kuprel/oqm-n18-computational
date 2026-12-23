import N18.Radial.ChartInnerNodes
import N18.Radial.ChartInnerPoleGrid
import N18.Radial.ChartInnerMainGrid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Chord N18.Interpolation.LabelLaw.Ball.Offers


theorem InnerNodes.valid (h : InnerNodes) :
    Middle.Data Middle.InnerGrid high (3/50) highPairs := by
  intro E hE he
  have u := InnerMain.bends hE
  have v := InnerPole.bends hE
  rcases h E hE he with ⟨a,b⟩|⟨a,b⟩|⟨a,b|b⟩
  · refine Or.inl ⟨?_,b.valid v (InnerPole.tip4 hE)⟩
    rcases a with a|a|a
    · exact Or.inl (a.valid u (InnerMain.tip4 hE))
    · exact Or.inr (Or.inl (a.valid u))
    · exact Or.inr (Or.inr (a.valid u (InnerMain.tip4 hE)))
  · exact Or.inr (Or.inl ⟨a.valid u (InnerMain.tip5 hE),b.valid v (fun y hy => relax (InnerPole.tip3 hE y hy) (by norm_num))⟩)
  · exact Or.inr (Or.inr ⟨u.fine a,Or.inl (v.fine b)⟩)
  · exact Or.inr (Or.inr ⟨u.fine a,Or.inr (InnerPole.special hE b)⟩)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
