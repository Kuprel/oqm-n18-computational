import N18.Radial.ChartMidDispatchScaleCanyonMesa
import N18.Radial.ChartMidDispatchSpurBluffOasis
import N18.Radial.ChartMidDispatchSpurBluffRidge
import N18.Radial.ChartMidDispatchSpurBluffCordillera

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchSecondColumn

theorem done : Area.Done 0 2052 5108 5162 :=
  (Area.above (Area.above ChartMidDispatchScaleCanyonMesa.done ChartMidDispatchSpurBluffOasis.done) (Area.above ChartMidDispatchSpurBluffRidge.done ChartMidDispatchSpurBluffCordillera.done))

end Chart.First.Inland.ChartMidDispatchSecondColumn
end N18.Interpolation.LabelLaw.Ball
