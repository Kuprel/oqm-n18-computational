import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep23
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [⟨120,Cruise.slim 5 40,24,1,Arch.closeWarm⟩,
   ⟨150,Cruise.slim 5 40,24,1,Arch.closeWarm⟩,
   ⟨185,Cruise.slim 5 40,24,1,Arch.closeWarm⟩]

theorem accepted : Endpoint.packed 30000 36000 999815 999910 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999815 999910 30000 36000 := Endpoint.packedLift accepted

end Chart.First.Inland.Sweep23
end
end N18.Interpolation.LabelLaw.Ball
