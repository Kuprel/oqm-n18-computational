import N18.Radial.ChartMidDispatchMeridianPalm
import N18.Radial.ChartMidMeridianPortPearA
import N18.Radial.ChartMidMeridianPortPearB
import N18.Radial.ChartMidMeridianPortPearC
import N18.Radial.ChartMidMeridianPortPoplarA
import N18.Radial.ChartMidMeridianPortPoplarB
import N18.Radial.ChartMidMeridianPortPoplarC
import N18.Radial.ChartMidMeridianPortPearD
import N18.Radial.ChartMidMeridianPortPoplarD
import N18.Radial.ChartMidMeridianPortPearWaveE
import N18.Radial.ChartMidMeridianPortQuartzA
import N18.Radial.ChartMidMeridianPortQuartzB
import N18.Radial.ChartMidMeridianPortQuartzC
import N18.Radial.ChartMidMeridianPortQuartzD
import N18.Radial.ChartMidMeridianPortQuartzE
import N18.Radial.ChartMidMeridianPortQuinceA
import N18.Radial.ChartMidMeridianPortQuinceB
import N18.Radial.ChartMidMeridianPortQuinceC
import N18.Radial.ChartMidMeridianPortQuinceD
import N18.Radial.ChartMidMeridianPortQuinceE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianQuince

theorem done : Area.Done 0 177498 6300 13000 :=
  (Area.above ChartMidDispatchMeridianPalm.done (Area.above (Area.across (Area.above (Area.across (Area.across ChartMidMeridianPortPearA.done ChartMidMeridianPortPearB.done) ChartMidMeridianPortPearC.done) (Area.across (Area.across ChartMidMeridianPortPoplarA.done ChartMidMeridianPortPoplarB.done) ChartMidMeridianPortPoplarC.done)) (Area.across (Area.above ChartMidMeridianPortPearD.done ChartMidMeridianPortPoplarD.done) ChartMidMeridianPortPearWaveE.done)) (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortQuartzA.done ChartMidMeridianPortQuartzB.done) ChartMidMeridianPortQuartzC.done) (Area.across ChartMidMeridianPortQuartzD.done ChartMidMeridianPortQuartzE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortQuinceA.done ChartMidMeridianPortQuinceB.done) ChartMidMeridianPortQuinceC.done) (Area.across ChartMidMeridianPortQuinceD.done ChartMidMeridianPortQuinceE.done)))))

end Chart.First.Inland.ChartMidDispatchMeridianQuince
end N18.Interpolation.LabelLaw.Ball
