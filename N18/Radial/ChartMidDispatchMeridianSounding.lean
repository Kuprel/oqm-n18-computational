import N18.Radial.ChartMidDispatchMeridianDawn
import N18.Radial.ChartMidDispatchMeridianSound
import N18.Radial.ChartMidMeridianLittoralSpit
import N18.Radial.ChartMidMeridianLittoralCliff
import N18.Radial.ChartMidDispatchMeridianReef

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianSounding

theorem done : Area.Done 0 20520 6300 13000 :=
  (Area.above ChartMidDispatchMeridianDawn.done (Area.across (Area.across ChartMidDispatchMeridianSound.done (Area.across ChartMidMeridianLittoralSpit.done ChartMidMeridianLittoralCliff.done)) ChartMidDispatchMeridianReef.done))

end Chart.First.Inland.ChartMidDispatchMeridianSounding
end N18.Interpolation.LabelLaw.Ball
