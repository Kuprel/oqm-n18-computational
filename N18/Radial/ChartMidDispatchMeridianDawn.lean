import N18.Radial.ChartMidMeridianConiferCoast
import N18.Radial.ChartMidMeridianConiferBay
import N18.Radial.ChartMidMeridianInletPier
import N18.Radial.ChartMidMeridianInletFirth
import N18.Radial.ChartMidMeridianInletDune
import N18.Radial.ChartMidMeridianInletMoor
import N18.Radial.ChartMidMeridianInletDike
import N18.Radial.ChartMidMeridianInletDelta
import N18.Radial.ChartMidMeridianInletShore
import N18.Radial.ChartMidMeridianConiferFjord
import N18.Radial.ChartMidMeridianConiferHarbour

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianDawn

theorem done : Area.Done 0 8208 6300 13000 :=
  (Area.across (Area.across (Area.across (Area.across ChartMidMeridianConiferCoast.done ChartMidMeridianConiferBay.done) (Area.across ChartMidMeridianInletPier.done ChartMidMeridianInletFirth.done)) (Area.across ChartMidMeridianInletDune.done ChartMidMeridianInletMoor.done)) (Area.across (Area.across ChartMidMeridianInletDike.done ChartMidMeridianInletDelta.done) (Area.across ChartMidMeridianInletShore.done (Area.across ChartMidMeridianConiferFjord.done ChartMidMeridianConiferHarbour.done))))

end Chart.First.Inland.ChartMidDispatchMeridianDawn
end N18.Interpolation.LabelLaw.Ball
