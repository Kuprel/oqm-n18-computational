import N18.Radial.ChartMidMeridianWithin
import N18.Radial.ChartMidDispatchMeridianBirch
import N18.Radial.ChartMidMeridianFoilPear
import N18.Radial.ChartMidMeridianFoilKite
import N18.Radial.ChartMidMeridianFoilMinnow
import N18.Radial.ChartMidMeridianFoilWren
import N18.Radial.ChartMidMeridianFoilDrop
import N18.Radial.ChartMidMeridianFoilMoss
import N18.Radial.ChartMidMeridianFoilTwin
import N18.Radial.ChartMidMeridianOceanRaft
import N18.Radial.ChartMidMeridianOceanBeacon
import N18.Radial.ChartMidMeridianOceanRope
import N18.Radial.ChartMidMeridianOceanLane
namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianLaurel

theorem done : Area.Done 0 29241 6300 13000 :=
  Area.above ChartMidDispatchMeridianBirch.done (Area.across (Area.across (Area.across (Area.across ChartMidMeridianFoilPear.done ChartMidMeridianFoilKite.done) (Area.across (Area.within (x:=28728) (y:=29241) (m:=7000) (n:=7450) ChartMidMeridianFoilMinnow.done (by decide +kernel)) (Area.within (x:=28728) (y:=29241) (m:=7450) (n:=7950) ChartMidMeridianFoilWren.done (by decide +kernel)))) (Area.across (Area.within (x:=28728) (y:=29241) (m:=7950) (n:=8650) ChartMidMeridianFoilDrop.done (by decide +kernel)) (Area.within (x:=28728) (y:=29241) (m:=8650) (n:=9450) ChartMidMeridianFoilMoss.done (by decide +kernel)))) (Area.across (Area.across (Area.within (x:=28728) (y:=29241) (m:=9450) (n:=10250) ChartMidMeridianFoilTwin.done (by decide +kernel)) (Area.within (x:=28728) (y:=29241) (m:=10250) (n:=11050) ChartMidMeridianOceanRaft.done (by decide +kernel))) (Area.across (Area.within (x:=28728) (y:=29241) (m:=11050) (n:=11700) ChartMidMeridianOceanBeacon.done (by decide +kernel)) (Area.across (Area.within (x:=28728) (y:=29241) (m:=11700) (n:=12350) ChartMidMeridianOceanRope.done (by decide +kernel)) (Area.within (x:=28728) (y:=29241) (m:=12350) (n:=13000) ChartMidMeridianOceanLane.done (by decide +kernel))))))

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianLaurel
