import N18.Radial.ChartMidDispatchMeridianRhombus
import N18.Radial.ChartMidMeridianPortRaspberryA
import N18.Radial.ChartMidMeridianPortReliefA
import N18.Radial.ChartMidMeridianPortRaspberryGroupB
import N18.Radial.ChartMidMeridianPortRaspberryGroupC
import N18.Radial.ChartMidMeridianPortRaspberryGroupD
import N18.Radial.ChartMidMeridianPortRaspberryGroupE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianRaspberry

theorem done : Area.Done 0 406704 6300 13000 :=
  (Area.above ChartMidDispatchMeridianRhombus.done (Area.across (Area.across (Area.across (Area.above ChartMidMeridianPortRaspberryA.done ChartMidMeridianPortReliefA.done) ChartMidMeridianPortRaspberryGroupB.done) ChartMidMeridianPortRaspberryGroupC.done) (Area.across ChartMidMeridianPortRaspberryGroupD.done ChartMidMeridianPortRaspberryGroupE.done)))

end Chart.First.Inland.ChartMidDispatchMeridianRaspberry
end N18.Interpolation.LabelLaw.Ball
