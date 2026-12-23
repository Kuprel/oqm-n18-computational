import N18.Radial.ChartMidMeridianWithin
import N18.Radial.ChartMidDispatchMeridianSounding
import N18.Radial.ChartMidMeridianCrestPebble
import N18.Radial.ChartMidMeridianCrestBreaker
import N18.Radial.ChartMidMeridianCrestWash
import N18.Radial.ChartMidMeridianOceanJet
import N18.Radial.ChartMidMeridianCrestCloud
import N18.Radial.ChartMidMeridianOceanLace
import N18.Radial.ChartMidMeridianCrestStrait
import N18.Radial.ChartMidMeridianCrestPier
import N18.Radial.ChartMidMeridianCrestSwell
import N18.Radial.ChartMidMeridianCrestPillar
import N18.Radial.ChartMidMeridianCrestBuoy
namespace N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianSpruce

theorem done : Area.Done 0 24624 6300 13000 :=
  Area.above ChartMidDispatchMeridianSounding.done (Area.across (Area.across (Area.across (Area.across ChartMidMeridianCrestPebble.done ChartMidMeridianCrestBreaker.done) (Area.across ChartMidMeridianCrestWash.done ChartMidMeridianOceanJet.done)) (Area.across ChartMidMeridianCrestCloud.done ChartMidMeridianOceanLace.done)) (Area.across (Area.across (Area.within (x:=20520) (y:=24624) (m:=9450) (n:=10250) ChartMidMeridianCrestStrait.done (by decide +kernel)) (Area.within (x:=20520) (y:=24624) (m:=10250) (n:=11050) ChartMidMeridianCrestPier.done (by decide +kernel))) (Area.across (Area.within (x:=20520) (y:=24624) (m:=11050) (n:=11700) ChartMidMeridianCrestSwell.done (by decide +kernel)) (Area.across (Area.within (x:=20520) (y:=24624) (m:=11700) (n:=12350) ChartMidMeridianCrestPillar.done (by decide +kernel)) (Area.within (x:=20520) (y:=24624) (m:=12350) (n:=13000) ChartMidMeridianCrestBuoy.done (by decide +kernel))))))

end N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.ChartMidDispatchMeridianSpruce
