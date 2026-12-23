import N18.Radial.ChartMidMeridianWithin
import N18.Radial.ChartMidDispatchMeridianLarch
import N18.Radial.ChartMidMeridianFoilAcorn
import N18.Radial.ChartMidMeridianFoilSeed
import N18.Radial.ChartMidMeridianFoilIvy
import N18.Radial.ChartMidMeridianFoilWhorl
import N18.Radial.ChartMidMeridianFoilFang
import N18.Radial.ChartMidMeridianFoilTwig
import N18.Radial.ChartMidMeridianFoilHarp
import N18.Radial.ChartMidMeridianOceanRaft
import N18.Radial.ChartMidMeridianCrestSwell
import N18.Radial.ChartMidMeridianCrestPillar
import N18.Radial.ChartMidMeridianCrestBuoy
namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianAlder

theorem done : Area.Done 0 27702 6300 13000 :=
  Area.above ChartMidDispatchMeridianLarch.done (Area.across (Area.across (Area.across (Area.across ChartMidMeridianFoilAcorn.done ChartMidMeridianFoilSeed.done) (Area.across ChartMidMeridianFoilIvy.done (Area.within (x:=26676) (y:=27702) (m:=7450) (n:=7950) ChartMidMeridianFoilWhorl.done (by decide +kernel)))) (Area.across (Area.within (x:=26676) (y:=27702) (m:=7950) (n:=8650) ChartMidMeridianFoilFang.done (by decide +kernel)) (Area.within (x:=26676) (y:=27702) (m:=8650) (n:=9450) ChartMidMeridianFoilTwig.done (by decide +kernel)))) (Area.across (Area.across (Area.within (x:=26676) (y:=27702) (m:=9450) (n:=10250) ChartMidMeridianFoilHarp.done (by decide +kernel)) (Area.within (x:=26676) (y:=27702) (m:=10250) (n:=11050) ChartMidMeridianOceanRaft.done (by decide +kernel))) (Area.across (Area.within (x:=26676) (y:=27702) (m:=11050) (n:=11700) ChartMidMeridianCrestSwell.done (by decide +kernel)) (Area.across (Area.within (x:=26676) (y:=27702) (m:=11700) (n:=12350) ChartMidMeridianCrestPillar.done (by decide +kernel)) (Area.within (x:=26676) (y:=27702) (m:=12350) (n:=13000) ChartMidMeridianCrestBuoy.done (by decide +kernel))))))

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianAlder
