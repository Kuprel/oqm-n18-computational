import N18.Radial.ChartFirstInlandSweep32A
import N18.Radial.ChartFirstInlandSweep32B

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep32
open Latitude.Dawn

theorem done : Done 999815 999910 12000 18000 :=
  across (Sweep32A.done) Sweep32B.done

end Chart.First.Inland.Sweep32
end
end N18.Interpolation.LabelLaw.Ball
