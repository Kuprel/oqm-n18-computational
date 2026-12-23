import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep19
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [⟨2,Cruise.slim 5 44,26,1,Arch.closeWarm⟩,
   ⟨6,Cruise.slim 5 44,26,1,Arch.closeWarm⟩,
   ⟨12,Cruise.slim 5 44,26,1,Arch.closeWarm⟩]

theorem accepted : Endpoint.packed 36000 42000 999988 1000000 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999988 1000000 36000 42000 := Endpoint.packedLift accepted

end Chart.First.Inland.Sweep19
end
end N18.Interpolation.LabelLaw.Ball
