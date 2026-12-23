import N18.Radial.ChartFirstInlandSweep33A
import N18.Radial.ChartFirstInlandSweep33B
import N18.Radial.ChartFirstInlandSweep33C

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep33
open Latitude.Dawn

theorem done : Done 999988 1000000 6000 12000 :=
  across (across (Sweep33A.done) Sweep33B.done) Sweep33C.done

end Chart.First.Inland.Sweep33
end
end N18.Interpolation.LabelLaw.Ball
