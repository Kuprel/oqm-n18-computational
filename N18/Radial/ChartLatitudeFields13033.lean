import N18.Radial.ChartMidDispatchSwingProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields13033
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨108390,131954,58555,60000,false,723,4757,[113103,117816,122528,127241,131954],[59277,60000]⟩

theorem accepted : Swing.trellised block 10100 13200 9 175 4 = true := by
  native_decide

theorem done : Area.Done 108390 131954 58555 60000 := Swing.lift accepted

end Chart.First.Inland.Fields13033
end
end N18.Interpolation.LabelLaw.Ball
