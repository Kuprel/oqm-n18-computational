import N18.Radial.ChartMidDispatchWeaveProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields13130
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨188505,216781,58555,60000,false,1445,2417,[190862,193218,195574,197931,200287,202643,205000,207356,209712,212068,214425,216781],[60000]⟩

theorem accepted : Weave.trellised block 9980 13060 10 175 2 4 = true := by
  native_decide

theorem done : Area.Done 188505 216781 58555 60000 := Weave.lift accepted

end Chart.First.Inland.Fields13130
end
end N18.Interpolation.LabelLaw.Ball
