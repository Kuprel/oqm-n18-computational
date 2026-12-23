import N18.Radial.ChartMidDispatchPeakHillside
import N18.Radial.ChartMidDispatchPeakRavine
import N18.Radial.ChartMidDispatchPeakGorge
import N18.Radial.ChartMidDispatchPeakSaddle

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchFirstColumn

theorem done : Area.Done 0 2052 5054 5108 :=
  (Area.above (Area.above ChartMidDispatchPeakHillside.done ChartMidDispatchPeakRavine.done) (Area.above ChartMidDispatchPeakGorge.done ChartMidDispatchPeakSaddle.done))

end Chart.First.Inland.ChartMidDispatchFirstColumn
end N18.Interpolation.LabelLaw.Ball
