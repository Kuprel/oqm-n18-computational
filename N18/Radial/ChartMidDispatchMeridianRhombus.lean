import N18.Radial.ChartMidDispatchMeridianRosebud
import N18.Radial.ChartMidMeridianPortReefGroupA
import N18.Radial.ChartMidMeridianPortReefGroupB
import N18.Radial.ChartMidMeridianPortReefGroupC
import N18.Radial.ChartMidMeridianPortReefGroupD
import N18.Radial.ChartMidMeridianPortReefGroupE
import N18.Radial.ChartMidMeridianPortRockGroupA
import N18.Radial.ChartMidMeridianPortRockGroupB
import N18.Radial.ChartMidMeridianPortRockGroupC
import N18.Radial.ChartMidMeridianPortRockGroupD
import N18.Radial.ChartMidMeridianPortRockGroupE
import N18.Radial.ChartMidMeridianPortRainbowGroupA
import N18.Radial.ChartMidMeridianPortRainbowGroupB
import N18.Radial.ChartMidMeridianPortRainbowGroupC
import N18.Radial.ChartMidMeridianPortRainbowGroupD
import N18.Radial.ChartMidMeridianPortRainbowGroupE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianRhombus

theorem done : Area.Done 0 390288 6300 13000 :=
  (Area.above ChartMidDispatchMeridianRosebud.done (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortReefGroupA.done ChartMidMeridianPortReefGroupB.done) ChartMidMeridianPortReefGroupC.done) (Area.across ChartMidMeridianPortReefGroupD.done ChartMidMeridianPortReefGroupE.done)) (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortRockGroupA.done ChartMidMeridianPortRockGroupB.done) ChartMidMeridianPortRockGroupC.done) (Area.across ChartMidMeridianPortRockGroupD.done ChartMidMeridianPortRockGroupE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortRainbowGroupA.done ChartMidMeridianPortRainbowGroupB.done) ChartMidMeridianPortRainbowGroupC.done) (Area.across ChartMidMeridianPortRainbowGroupD.done ChartMidMeridianPortRainbowGroupE.done)))))

end Chart.First.Inland.ChartMidDispatchMeridianRhombus
end N18.Interpolation.LabelLaw.Ball
