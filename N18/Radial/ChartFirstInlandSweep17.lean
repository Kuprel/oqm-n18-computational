import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep17
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [⟨3,Cruise.slim 5 40,24,1,Arch.closeWarm⟩,
   ⟨12,Cruise.slim 5 40,24,1,Arch.closeWarm⟩]

theorem accepted : Endpoint.packed 42000 45000 999988 1000000 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999988 1000000 42000 45000 := Endpoint.packedLift accepted

end Chart.First.Inland.Sweep17
end
end N18.Interpolation.LabelLaw.Ball
