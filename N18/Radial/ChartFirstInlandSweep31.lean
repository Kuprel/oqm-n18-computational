import N18.Radial.ChartFirstInlandSweep31A
import N18.Radial.ChartFirstInlandSweep31B

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep31
open Latitude.Dawn

theorem done : Done 999910 999988 12000 18000 :=
  across (Sweep31A.done) Sweep31B.done

end Chart.First.Inland.Sweep31
end
end N18.Interpolation.LabelLaw.Ball
