import N18.Radial.ChartMidDispatchMeridianQueen
import N18.Radial.ChartMidMeridianPortQuailA
import N18.Radial.ChartMidMeridianPortQuailB
import N18.Radial.ChartMidMeridianPortQuailC
import N18.Radial.ChartMidMeridianPortQuailD
import N18.Radial.ChartMidMeridianPortQuailE
import N18.Radial.ChartMidMeridianPortQuayGroupA
import N18.Radial.ChartMidMeridianPortQuayGroupB
import N18.Radial.ChartMidMeridianPortQuayGroupC
import N18.Radial.ChartMidMeridianPortQuayGroupD
import N18.Radial.ChartMidMeridianPortQuayGroupE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianQuay

theorem done : Area.Done 0 234954 6300 13000 :=
  (Area.above ChartMidDispatchMeridianQueen.done (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortQuailA.done ChartMidMeridianPortQuailB.done) ChartMidMeridianPortQuailC.done) (Area.across ChartMidMeridianPortQuailD.done ChartMidMeridianPortQuailE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortQuayGroupA.done ChartMidMeridianPortQuayGroupB.done) ChartMidMeridianPortQuayGroupC.done) (Area.across ChartMidMeridianPortQuayGroupD.done ChartMidMeridianPortQuayGroupE.done))))

end Chart.First.Inland.ChartMidDispatchMeridianQuay
end N18.Interpolation.LabelLaw.Ball
