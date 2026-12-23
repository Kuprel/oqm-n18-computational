import N18.Radial.ChartMidMeridianWithin
import N18.Radial.ChartMidDispatchMeridianAlder
import N18.Radial.ChartMidMeridianFoilBox
import N18.Radial.ChartMidMeridianFoilSpring
import N18.Radial.ChartMidMeridianFoilGale
import N18.Radial.ChartMidMeridianFoilWhorl
import N18.Radial.ChartMidMeridianFoilFang
import N18.Radial.ChartMidMeridianFoilTwig
import N18.Radial.ChartMidMeridianFoilHarp
import N18.Radial.ChartMidMeridianOceanRaft
import N18.Radial.ChartMidMeridianCrestSwell
import N18.Radial.ChartMidMeridianCrestPillar
import N18.Radial.ChartMidMeridianCrestBuoy
namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianBirch

theorem done : Area.Done 0 28728 6300 13000 :=
  Area.above ChartMidDispatchMeridianAlder.done (Area.across (Area.across (Area.across (Area.across ChartMidMeridianFoilBox.done ChartMidMeridianFoilSpring.done) (Area.across ChartMidMeridianFoilGale.done (Area.within (x:=27702) (y:=28728) (m:=7450) (n:=7950) ChartMidMeridianFoilWhorl.done (by decide +kernel)))) (Area.across (Area.within (x:=27702) (y:=28728) (m:=7950) (n:=8650) ChartMidMeridianFoilFang.done (by decide +kernel)) (Area.within (x:=27702) (y:=28728) (m:=8650) (n:=9450) ChartMidMeridianFoilTwig.done (by decide +kernel)))) (Area.across (Area.across (Area.within (x:=27702) (y:=28728) (m:=9450) (n:=10250) ChartMidMeridianFoilHarp.done (by decide +kernel)) (Area.within (x:=27702) (y:=28728) (m:=10250) (n:=11050) ChartMidMeridianOceanRaft.done (by decide +kernel))) (Area.across (Area.within (x:=27702) (y:=28728) (m:=11050) (n:=11700) ChartMidMeridianCrestSwell.done (by decide +kernel)) (Area.across (Area.within (x:=27702) (y:=28728) (m:=11700) (n:=12350) ChartMidMeridianCrestPillar.done (by decide +kernel)) (Area.within (x:=27702) (y:=28728) (m:=12350) (n:=13000) ChartMidMeridianCrestBuoy.done (by decide +kernel))))))

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianBirch
