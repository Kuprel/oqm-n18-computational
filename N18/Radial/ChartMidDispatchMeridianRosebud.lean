import N18.Radial.ChartMidDispatchMeridianQuiver
import N18.Radial.ChartMidMeridianPortRiverA
import N18.Radial.ChartMidMeridianPortRoseA
import N18.Radial.ChartMidMeridianPortRiverGroupB
import N18.Radial.ChartMidMeridianPortRiverGroupC
import N18.Radial.ChartMidMeridianPortRiverGroupD
import N18.Radial.ChartMidMeridianPortRiverGroupE
import N18.Radial.ChartMidMeridianPortRosebudGroupA
import N18.Radial.ChartMidMeridianPortRosebudGroupB
import N18.Radial.ChartMidMeridianPortRosebudGroupC
import N18.Radial.ChartMidMeridianPortRosebudGroupD
import N18.Radial.ChartMidMeridianPortRosebudGroupE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianRosebud

theorem done : Area.Done 0 341040 6300 13000 :=
  (Area.above ChartMidDispatchMeridianQuiver.done (Area.above (Area.across (Area.across (Area.across (Area.above ChartMidMeridianPortRiverA.done ChartMidMeridianPortRoseA.done) ChartMidMeridianPortRiverGroupB.done) ChartMidMeridianPortRiverGroupC.done) (Area.across ChartMidMeridianPortRiverGroupD.done ChartMidMeridianPortRiverGroupE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortRosebudGroupA.done ChartMidMeridianPortRosebudGroupB.done) ChartMidMeridianPortRosebudGroupC.done) (Area.across ChartMidMeridianPortRosebudGroupD.done ChartMidMeridianPortRosebudGroupE.done))))

end Chart.First.Inland.ChartMidDispatchMeridianRosebud
end N18.Interpolation.LabelLaw.Ball
