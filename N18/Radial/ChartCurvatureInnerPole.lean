import N18.Radial.ChartCurvatureSweepProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power Fixed

namespace InnerPole

def pieces : List Sweep :=
  [⟨3/50,0/1000,15/1000,99/100,1,400,28,107/100,false⟩,
   ⟨3/50,15/1000,30/1000,99/100,1,400,28,107/100,false⟩,
   ⟨3/50,30/1000,45/1000,99/100,1,400,28,107/100,false⟩,
   ⟨3/50,45/1000,60/1000,99/100,1,400,28,107/100,false⟩,
   ⟨3/50,0/1000,6/1000,99/100,1,400,9,569/100,true⟩,
   ⟨3/50,6/1000,15/1000,99/100,1,400,13,524/100,true⟩,
   ⟨3/50,15/1000,30/1000,99/100,1,400,21,460/100,true⟩,
   ⟨3/50,30/1000,45/1000,99/100,1,400,21,366/100,true⟩,
   ⟨3/50,45/1000,60/1000,99/100,1,400,21,300/100,true⟩,
   ⟨3/50,0/1000,0/1000,99/100,1,400,1,560/100,true⟩,
   ⟨3/50,15/1000,15/1000,99/100,1,400,1,450/100,true⟩,
   ⟨3/50,30/1000,30/1000,99/100,1,400,1,360/100,true⟩,
   ⟨3/50,45/1000,45/1000,99/100,1,400,1,290/100,true⟩,
   ⟨3/50,60/1000,60/1000,99/100,1,400,1,271/100,true⟩]

def test (M : Fast.Two Metric) := pieces.all (fun s => s.check M)

theorem checked : test (metrics (profiles Records.polar Records.high)) = true := by native_decide

theorem covers {s : Sweep} (hs : s ∈ pieces) : s.Covers (profiles Records.polar Records.high) :=
  Sweep.sound (List.all_eq_true.mp checked s hs)

end InnerPole

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
