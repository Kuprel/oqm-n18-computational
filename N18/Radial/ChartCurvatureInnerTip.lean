import N18.Radial.ChartCurvatureSweepProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature


namespace InnerMain

def tip : Sweep := ⟨3/50,3/100,3/50,977012/1000000,99/100,192,24,23/10,false⟩

theorem tip_checked : tip.check (metrics (profiles Records.low Records.high)) = true := by
  native_decide

theorem tip_covers : tip.Covers (profiles Records.low Records.high) :=
  Sweep.sound tip_checked

end InnerMain

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
