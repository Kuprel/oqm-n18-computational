import N18.Radial.ChartLatitudeTrellis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields1929
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨9425,30632,57111,58555,false,722,1182,[10603,11781,12959,14137,15316,16494,17672,18850,20028,21206,22385,23563,24741,25919,27097,28275,29454,30632],[57833,58555]⟩

theorem accepted : Bookends.valid block 9950 13050 9 175 = true := by
  rw [← Bookends.trellised_eq]
  native_decide

theorem done : Area.Done 9425 30632 57111 58555 := Bookends.lift accepted

end Chart.First.Inland.Fields1929
end
end N18.Interpolation.LabelLaw.Ball
