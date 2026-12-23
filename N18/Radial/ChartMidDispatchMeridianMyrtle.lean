import N18.Radial.ChartMidDispatchMeridianMaple
import N18.Radial.ChartMidMeridianPondMyrtleA
import N18.Radial.ChartMidMeridianPortMyrtleB
import N18.Radial.ChartMidMeridianPortMyrtleC
import N18.Radial.ChartMidMeridianPortMyrtleD
import N18.Radial.ChartMidMeridianPortMyrtleE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianMyrtle

theorem done : Area.Done 0 62586 6300 13000 :=
  (Area.above ChartMidDispatchMeridianMaple.done (Area.across (Area.across (Area.across ChartMidMeridianPondMyrtleA.done ChartMidMeridianPortMyrtleB.done) ChartMidMeridianPortMyrtleC.done) (Area.across ChartMidMeridianPortMyrtleD.done ChartMidMeridianPortMyrtleE.done)))

end Chart.First.Inland.ChartMidDispatchMeridianMyrtle
end N18.Interpolation.LabelLaw.Ball
