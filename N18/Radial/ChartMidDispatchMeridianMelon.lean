import N18.Radial.ChartMidDispatchMeridianMango
import N18.Radial.ChartMidMeridianPondMelonA
import N18.Radial.ChartMidMeridianPondMelonB
import N18.Radial.ChartMidMeridianPondMelonC
import N18.Radial.ChartMidMeridianPondMelonD
import N18.Radial.ChartMidMeridianPondMelonE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianMelon

theorem done : Area.Done 0 46170 6300 13000 :=
  (Area.above ChartMidDispatchMeridianMango.done (Area.across (Area.across (Area.across ChartMidMeridianPondMelonA.done ChartMidMeridianPondMelonB.done) ChartMidMeridianPondMelonC.done) (Area.across ChartMidMeridianPondMelonD.done ChartMidMeridianPondMelonE.done)))

end Chart.First.Inland.ChartMidDispatchMeridianMelon
end N18.Interpolation.LabelLaw.Ball
