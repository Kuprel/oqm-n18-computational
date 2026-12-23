import N18.Radial.ChartMidTape
import N18.Radial.ChartMidOuter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chart.Lattice (design)

namespace OuterSample

def site : Site := ⟨true,false,70000,0⟩
def mesh := design 56000

theorem valid : site.Valid := by unfold Site.Valid; decide

theorem tables : site.Tables := by
  unfold Site.Tables Cosine.Good
  native_decide

theorem geometry : mesh.cols = 57 ∧ (Fin.foldl 13 (fun t i => t + mesh.rows i) 0) = 34 := by
  native_decide

end OuterSample

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
