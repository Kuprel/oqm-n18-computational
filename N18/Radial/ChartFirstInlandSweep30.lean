import N18.Radial.ChartFirstInlandSweep30A
import N18.Radial.ChartFirstInlandSweep30B

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep30
open Latitude.Dawn

theorem done : Done 999988 1000000 12000 18000 :=
  across (Sweep30A.done) Sweep30B.done

end Chart.First.Inland.Sweep30
end
end N18.Interpolation.LabelLaw.Ball
