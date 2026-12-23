import N18.Radial.ChartMidDispatchMeridianMelon
import N18.Radial.ChartMidMeridianPondMapleA
import N18.Radial.ChartMidMeridianPondMapleB
import N18.Radial.ChartMidMeridianPondMapleC
import N18.Radial.ChartMidMeridianPondMapleD
import N18.Radial.ChartMidMeridianPondMapleE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianMaple

theorem done : Area.Done 0 54378 6300 13000 :=
  (Area.above ChartMidDispatchMeridianMelon.done (Area.across (Area.across (Area.across ChartMidMeridianPondMapleA.done ChartMidMeridianPondMapleB.done) ChartMidMeridianPondMapleC.done) (Area.across ChartMidMeridianPondMapleD.done ChartMidMeridianPondMapleE.done)))

end Chart.First.Inland.ChartMidDispatchMeridianMaple
end N18.Interpolation.LabelLaw.Ball
