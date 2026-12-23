import N18.Radial.ChartMidDispatchTandemInner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields13013
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨89540,108390,58555,60000,false,723,1188,[90718,91896,93074,94252,95431,96609,97787,98965,100143,101321,102500,103678,104856,106034,107212,108390],[59277,60000]⟩

theorem accepted : Tandem.trellised block 10100 13200 9 175 = true := by
  native_decide

theorem done : Area.Done 89540 108390 58555 60000 := Tandem.lift accepted

end Chart.First.Inland.Fields13013
end
end N18.Interpolation.LabelLaw.Ball
