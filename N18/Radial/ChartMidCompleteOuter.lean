import N18.Radial.ChartMidRunOL60000
import N18.Radial.ChartMidRunOH60000
import N18.Radial.ChartMidRunOL70000
import N18.Radial.ChartMidRunOH70000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

theorem wholeOuter : OuterRows :=
  ⟨oL60000,oH60000,oL70000,oH70000⟩

theorem outerNodes : Curvature.OuterNodes := wholeOuter.valid

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
