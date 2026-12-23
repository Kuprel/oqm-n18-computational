import N18.Radial.ChartMidMeridianWithin
import N18.Radial.ChartMidDispatchMeridianSpruce
import N18.Radial.ChartMidMeridianOceanPond
import N18.Radial.ChartMidMeridianFoilWood
import N18.Radial.ChartMidMeridianFoilDusk
import N18.Radial.ChartMidMeridianFoilQuill
import N18.Radial.ChartMidMeridianFoilPearl
import N18.Radial.ChartMidMeridianFoilGlove
import N18.Radial.ChartMidMeridianCrestStrait
import N18.Radial.ChartMidMeridianCrestPier
import N18.Radial.ChartMidMeridianCrestSwell
import N18.Radial.ChartMidMeridianCrestPillar
import N18.Radial.ChartMidMeridianCrestBuoy
namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianLarch

theorem done : Area.Done 0 26676 6300 13000 :=
  Area.above ChartMidDispatchMeridianSpruce.done (Area.across (Area.across (Area.across (Area.across ChartMidMeridianOceanPond.done ChartMidMeridianFoilWood.done) (Area.across ChartMidMeridianFoilDusk.done ChartMidMeridianFoilQuill.done)) (Area.across ChartMidMeridianFoilPearl.done ChartMidMeridianFoilGlove.done)) (Area.across (Area.across (Area.within (x:=24624) (y:=26676) (m:=9450) (n:=10250) ChartMidMeridianCrestStrait.done (by decide +kernel)) (Area.within (x:=24624) (y:=26676) (m:=10250) (n:=11050) ChartMidMeridianCrestPier.done (by decide +kernel))) (Area.across (Area.within (x:=24624) (y:=26676) (m:=11050) (n:=11700) ChartMidMeridianCrestSwell.done (by decide +kernel)) (Area.across (Area.within (x:=24624) (y:=26676) (m:=11700) (n:=12350) ChartMidMeridianCrestPillar.done (by decide +kernel)) (Area.within (x:=24624) (y:=26676) (m:=12350) (n:=13000) ChartMidMeridianCrestBuoy.done (by decide +kernel))))))

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianLarch
