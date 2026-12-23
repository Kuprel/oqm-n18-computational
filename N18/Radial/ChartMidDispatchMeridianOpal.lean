import N18.Radial.ChartMidDispatchMeridianNettle
import N18.Radial.ChartMidMeridianPortOasisNarrowA
import N18.Radial.ChartMidMeridianPortOasisB
import N18.Radial.ChartMidMeridianPortOasisC
import N18.Radial.ChartMidMeridianPortOasisD
import N18.Radial.ChartMidMeridianPortOasisE
import N18.Radial.ChartMidMeridianPortOpalNarrowA
import N18.Radial.ChartMidMeridianPortOpalB
import N18.Radial.ChartMidMeridianPortOpalC
import N18.Radial.ChartMidMeridianPortOpalD
import N18.Radial.ChartMidMeridianPortOpalE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianOpal

theorem done : Area.Done 0 87210 6300 13000 :=
  (Area.above ChartMidDispatchMeridianNettle.done (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortOasisNarrowA.done ChartMidMeridianPortOasisB.done) ChartMidMeridianPortOasisC.done) (Area.across ChartMidMeridianPortOasisD.done ChartMidMeridianPortOasisE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortOpalNarrowA.done ChartMidMeridianPortOpalB.done) ChartMidMeridianPortOpalC.done) (Area.across ChartMidMeridianPortOpalD.done ChartMidMeridianPortOpalE.done))))

end Chart.First.Inland.ChartMidDispatchMeridianOpal
end N18.Interpolation.LabelLaw.Ball
