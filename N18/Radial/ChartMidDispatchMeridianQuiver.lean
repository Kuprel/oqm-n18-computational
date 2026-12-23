import N18.Radial.ChartMidDispatchMeridianQuay
import N18.Radial.ChartMidMeridianPortQuokkaGroupA
import N18.Radial.ChartMidMeridianPortQuokkaGroupB
import N18.Radial.ChartMidMeridianPortQuokkaGroupC
import N18.Radial.ChartMidMeridianPortQuokkaGroupD
import N18.Radial.ChartMidMeridianPortQuokkaGroupE
import N18.Radial.ChartMidMeridianPortQuiverGroupA
import N18.Radial.ChartMidMeridianPortQuiverGroupB
import N18.Radial.ChartMidMeridianPortQuiverGroupC
import N18.Radial.ChartMidMeridianPortQuiverGroupD
import N18.Radial.ChartMidMeridianPortQuiverGroupE
import N18.Radial.ChartMidDispatchMeridianLizard

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianQuiver

theorem done : Area.Done 0 308208 6300 13000 :=
  (Area.above ChartMidDispatchMeridianQuay.done (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortQuokkaGroupA.done ChartMidMeridianPortQuokkaGroupB.done) ChartMidMeridianPortQuokkaGroupC.done) (Area.across ChartMidMeridianPortQuokkaGroupD.done ChartMidMeridianPortQuokkaGroupE.done)) (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortQuiverGroupA.done ChartMidMeridianPortQuiverGroupB.done) ChartMidMeridianPortQuiverGroupC.done) (Area.across ChartMidMeridianPortQuiverGroupD.done ChartMidMeridianPortQuiverGroupE.done)) ChartMidDispatchMeridianLizard.done)))

end Chart.First.Inland.ChartMidDispatchMeridianQuiver
end N18.Interpolation.LabelLaw.Ball
