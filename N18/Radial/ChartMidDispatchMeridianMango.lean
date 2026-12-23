import N18.Radial.ChartMidDispatchMeridianJuniper
import N18.Radial.ChartMidMeridianPondMangoA
import N18.Radial.ChartMidMeridianPondMangoB
import N18.Radial.ChartMidMeridianPondMangoC
import N18.Radial.ChartMidMeridianPondMangoD
import N18.Radial.ChartMidMeridianPondMangoE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianMango

theorem done : Area.Done 0 37962 6300 13000 :=
  (Area.above ChartMidDispatchMeridianJuniper.done (Area.across (Area.across (Area.across ChartMidMeridianPondMangoA.done ChartMidMeridianPondMangoB.done) ChartMidMeridianPondMangoC.done) (Area.across ChartMidMeridianPondMangoD.done ChartMidMeridianPondMangoE.done)))

end Chart.First.Inland.ChartMidDispatchMeridianMango
end N18.Interpolation.LabelLaw.Ball
