import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep25
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [⟨28,Cruise.slim 5 40,24,1,Arch.closeWarm⟩,
   ⟨54,Cruise.slim 5 40,24,1,Arch.closeWarm⟩,
   ⟨90,Cruise.slim 5 40,24,1,Arch.closeWarm⟩]

theorem accepted : Endpoint.packed 24000 30000 999910 999988 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999910 999988 24000 30000 := Endpoint.packedLift accepted

end Chart.First.Inland.Sweep25
end
end N18.Interpolation.LabelLaw.Ball
