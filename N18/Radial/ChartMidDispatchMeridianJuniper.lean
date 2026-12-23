import N18.Radial.ChartMidMeridianWithin
import N18.Radial.ChartMidDispatchMeridianLaurel
import N18.Radial.ChartMidMeridianFoilSpire
import N18.Radial.ChartMidMeridianFoilTern
import N18.Radial.ChartMidMeridianFoilMinnow
import N18.Radial.ChartMidMeridianFoilWren
import N18.Radial.ChartMidMeridianFoilDrop
import N18.Radial.ChartMidMeridianFoilMoss
import N18.Radial.ChartMidMeridianFoilTwin
import N18.Radial.ChartMidMeridianOceanRaft
import N18.Radial.ChartMidMeridianOceanBeacon
import N18.Radial.ChartMidMeridianOceanRope
import N18.Radial.ChartMidMeridianOceanLane
namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianJuniper

theorem done : Area.Done 0 29754 6300 13000 :=
  Area.above ChartMidDispatchMeridianLaurel.done (Area.across (Area.across (Area.across (Area.across ChartMidMeridianFoilSpire.done ChartMidMeridianFoilTern.done) (Area.across (Area.within (x:=29241) (y:=29754) (m:=7000) (n:=7450) ChartMidMeridianFoilMinnow.done (by decide +kernel)) (Area.within (x:=29241) (y:=29754) (m:=7450) (n:=7950) ChartMidMeridianFoilWren.done (by decide +kernel)))) (Area.across (Area.within (x:=29241) (y:=29754) (m:=7950) (n:=8650) ChartMidMeridianFoilDrop.done (by decide +kernel)) (Area.within (x:=29241) (y:=29754) (m:=8650) (n:=9450) ChartMidMeridianFoilMoss.done (by decide +kernel)))) (Area.across (Area.across (Area.within (x:=29241) (y:=29754) (m:=9450) (n:=10250) ChartMidMeridianFoilTwin.done (by decide +kernel)) (Area.within (x:=29241) (y:=29754) (m:=10250) (n:=11050) ChartMidMeridianOceanRaft.done (by decide +kernel))) (Area.across (Area.within (x:=29241) (y:=29754) (m:=11050) (n:=11700) ChartMidMeridianOceanBeacon.done (by decide +kernel)) (Area.across (Area.within (x:=29241) (y:=29754) (m:=11700) (n:=12350) ChartMidMeridianOceanRope.done (by decide +kernel)) (Area.within (x:=29241) (y:=29754) (m:=12350) (n:=13000) ChartMidMeridianOceanLane.done (by decide +kernel))))))

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianJuniper
