import N18.Radial.ChartMidDispatchMeridianOpal
import N18.Radial.ChartMidMeridianPortOrbitA
import N18.Radial.ChartMidMeridianPortOrbitB
import N18.Radial.ChartMidMeridianPortOrbitC
import N18.Radial.ChartMidMeridianPortOrbitD
import N18.Radial.ChartMidMeridianPortOrbitE
import N18.Radial.ChartMidMeridianPortOceanA
import N18.Radial.ChartMidMeridianPortOceanB
import N18.Radial.ChartMidMeridianPortOceanC
import N18.Radial.ChartMidMeridianPortOceanD
import N18.Radial.ChartMidMeridianPortOceanE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianOcean

theorem done : Area.Done 0 103626 6300 13000 :=
  (Area.above ChartMidDispatchMeridianOpal.done (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortOrbitA.done ChartMidMeridianPortOrbitB.done) ChartMidMeridianPortOrbitC.done) (Area.across ChartMidMeridianPortOrbitD.done ChartMidMeridianPortOrbitE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortOceanA.done ChartMidMeridianPortOceanB.done) ChartMidMeridianPortOceanC.done) (Area.across ChartMidMeridianPortOceanD.done ChartMidMeridianPortOceanE.done))))

end Chart.First.Inland.ChartMidDispatchMeridianOcean
end N18.Interpolation.LabelLaw.Ball
