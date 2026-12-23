import N18.Radial.ChartLatitudeTrellis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields1916
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨0,9425,57111,58555,false,722,1182,[1178,2356,3534,4712,5890,7068,8247,9425],[57833,58555]⟩

theorem accepted : Bookends.valid block 9950 13050 9 175 = true := by
  rw [← Bookends.trellised_eq]
  native_decide

theorem done : Area.Done 0 9425 57111 58555 := Bookends.lift accepted

end Chart.First.Inland.Fields1916
end
end N18.Interpolation.LabelLaw.Ball
