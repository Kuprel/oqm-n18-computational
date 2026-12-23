import N18.Radial.ChartLatitudeTrellis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields1915
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨30632,49482,58555,60000,false,723,1183,[31810,32988,34166,35344,36522,37701,38879,40057,41235,42413,43591,44770,45948,47126,48304,49482],[59277,60000]⟩

theorem accepted : Bookends.valid block 10100 13200 8 175 = true := by
  rw [← Bookends.trellised_eq]
  native_decide

theorem done : Area.Done 30632 49482 58555 60000 := Bookends.lift accepted

end Chart.First.Inland.Fields1915
end
end N18.Interpolation.LabelLaw.Ball
