import N18.Radial.ChartFirstInlandSweep36B
import N18.Radial.ChartFirstInlandSweep36A

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep36
open Latitude.Dawn

theorem done : Done 999815 1000000 5000 6000 :=
  above (Sweep36B.done) Sweep36A.done

end Chart.First.Inland.Sweep36
end
end N18.Interpolation.LabelLaw.Ball
