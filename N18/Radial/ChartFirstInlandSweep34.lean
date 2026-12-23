import N18.Radial.ChartFirstInlandSweep34A
import N18.Radial.ChartFirstInlandSweep34B
import N18.Radial.ChartFirstInlandSweep34C

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep34
open Latitude.Dawn

theorem done : Done 999910 999988 6000 12000 :=
  across (across (Sweep34A.done) Sweep34B.done) Sweep34C.done

end Chart.First.Inland.Sweep34
end
end N18.Interpolation.LabelLaw.Ball
