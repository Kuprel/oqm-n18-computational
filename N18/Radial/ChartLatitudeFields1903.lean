import N18.Radial.ChartLatitudeTrellis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields1903
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨21206,30632,58555,60000,false,723,1182,[22385,23563,24741,25919,27097,28275,29454,30632],[59278,60000]⟩

theorem accepted : Bookends.valid block 10100 13200 8 175 = true := by
  rw [← Bookends.trellised_eq]
  native_decide

theorem done : Area.Done 21206 30632 58555 60000 := Bookends.lift accepted

end Chart.First.Inland.Fields1903
end
end N18.Interpolation.LabelLaw.Ball
