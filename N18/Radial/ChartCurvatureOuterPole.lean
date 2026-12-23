import N18.Radial.ChartCurvatureSweepProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

namespace OuterPole
open Records

def config : Sweep := ⟨7/100,3/50,7/100,99/100,1,288,40,92/100,false⟩

def along (x : ℚ) : Sweep :=
  {config with c0 := x, c1 := x, n := 1, cap := 265/100, tilt := true}

def endpoints : List ℚ := [3/50,31/500,8/125,33/500,17/250,7/100]

def test (M : Fast.Two Metric) : Bool :=
  config.check M && endpoints.all (fun c => (along c).check M)

theorem checked : test (metrics (profiles Records.polar Records.outer)) = true := by
  native_decide

theorem bias : config.Covers (profiles Records.polar Records.outer) :=
  Sweep.sound ((Bool.and_eq_true _ _).mp checked).1

theorem angle {c : ℚ} (h : c ∈ endpoints) :
    (along c).Covers (profiles Records.polar Records.outer) :=
  Sweep.sound (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp checked).2 c h)

end OuterPole

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
