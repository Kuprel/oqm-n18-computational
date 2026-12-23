import N18.Radial.ChartMidDispatchMeridianOcean
import N18.Radial.ChartMidMeridianPortOrangeA
import N18.Radial.ChartMidMeridianPortOrangeB
import N18.Radial.ChartMidMeridianPortOrangeC
import N18.Radial.ChartMidMeridianPortOrangeD
import N18.Radial.ChartMidMeridianPortOrangeE
import N18.Radial.ChartMidMeridianPortOrchidA
import N18.Radial.ChartMidMeridianPortOrchidB
import N18.Radial.ChartMidMeridianPortOrchidC
import N18.Radial.ChartMidMeridianPortOrchidD
import N18.Radial.ChartMidMeridianPortOrchidE
import N18.Radial.ChartMidMeridianPortOliveA
import N18.Radial.ChartMidMeridianPortOliveB
import N18.Radial.ChartMidMeridianPortOliveC
import N18.Radial.ChartMidMeridianPortOliveD
import N18.Radial.ChartMidMeridianPortOliveE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianOlive

theorem done : Area.Done 0 128250 6300 13000 :=
  (Area.above ChartMidDispatchMeridianOcean.done (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortOrangeA.done ChartMidMeridianPortOrangeB.done) ChartMidMeridianPortOrangeC.done) (Area.across ChartMidMeridianPortOrangeD.done ChartMidMeridianPortOrangeE.done)) (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortOrchidA.done ChartMidMeridianPortOrchidB.done) ChartMidMeridianPortOrchidC.done) (Area.across ChartMidMeridianPortOrchidD.done ChartMidMeridianPortOrchidE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortOliveA.done ChartMidMeridianPortOliveB.done) ChartMidMeridianPortOliveC.done) (Area.across ChartMidMeridianPortOliveD.done ChartMidMeridianPortOliveE.done)))))

end Chart.First.Inland.ChartMidDispatchMeridianOlive
end N18.Interpolation.LabelLaw.Ball
