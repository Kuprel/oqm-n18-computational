import N18.Radial.ChartMidMeridianPondLemonA
import N18.Radial.ChartMidMeridianPondLemonB
import N18.Radial.ChartMidMeridianPondLemonC
import N18.Radial.ChartMidMeridianPondLemonD
import N18.Radial.ChartMidMeridianPondLemonE
import N18.Radial.ChartMidDispatchMeridianLagoon

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianLemon

theorem done : Area.Done 291792 308208 6300 13000 :=
  (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPondLemonA.done ChartMidMeridianPondLemonB.done) ChartMidMeridianPondLemonC.done) (Area.across ChartMidMeridianPondLemonD.done ChartMidMeridianPondLemonE.done)) ChartMidDispatchMeridianLagoon.done)

end Chart.First.Inland.ChartMidDispatchMeridianLemon
end N18.Interpolation.LabelLaw.Ball
