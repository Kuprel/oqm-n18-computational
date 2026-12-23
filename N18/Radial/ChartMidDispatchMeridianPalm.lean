import N18.Radial.ChartMidDispatchMeridianOlive
import N18.Radial.ChartMidMeridianPortPineA
import N18.Radial.ChartMidMeridianPortPineB
import N18.Radial.ChartMidMeridianPortPineC
import N18.Radial.ChartMidMeridianPortPineD
import N18.Radial.ChartMidMeridianPortPineE
import N18.Radial.ChartMidMeridianPortPalmA
import N18.Radial.ChartMidMeridianPortPalmB
import N18.Radial.ChartMidMeridianPortPalmC
import N18.Radial.ChartMidMeridianPortPalmD
import N18.Radial.ChartMidMeridianPortPalmE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianPalm

theorem done : Area.Done 0 144666 6300 13000 :=
  (Area.above ChartMidDispatchMeridianOlive.done (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortPineA.done ChartMidMeridianPortPineB.done) ChartMidMeridianPortPineC.done) (Area.across ChartMidMeridianPortPineD.done ChartMidMeridianPortPineE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortPalmA.done ChartMidMeridianPortPalmB.done) ChartMidMeridianPortPalmC.done) (Area.across ChartMidMeridianPortPalmD.done ChartMidMeridianPortPalmE.done))))

end Chart.First.Inland.ChartMidDispatchMeridianPalm
end N18.Interpolation.LabelLaw.Ball
