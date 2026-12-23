import N18.Radial.ChartFirstInlandSweep35A
import N18.Radial.ChartFirstInlandSweep35B
import N18.Radial.ChartFirstInlandSweep35C

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep35
open Latitude.Dawn

theorem done : Done 999815 999910 6000 12000 :=
  across (across (Sweep35A.done) Sweep35B.done) Sweep35C.done

end Chart.First.Inland.Sweep35
end
end N18.Interpolation.LabelLaw.Ball
