import N18.Radial.ChartMidMeridianLittoralCurrent
import N18.Radial.ChartMidMeridianLittoralShelf
import N18.Radial.ChartMidMeridianStrandBluff
import N18.Radial.ChartMidMeridianStrandQuay
import N18.Radial.ChartMidMeridianStrandJetty
import N18.Radial.ChartMidMeridianStrandLead
import N18.Radial.ChartMidMeridianStrandDock

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianReef

theorem done : Area.Done 8208 20520 8650 13000 :=
  (Area.across (Area.across (Area.across ChartMidMeridianLittoralCurrent.done ChartMidMeridianLittoralShelf.done) ChartMidMeridianStrandBluff.done) (Area.across (Area.across ChartMidMeridianStrandQuay.done ChartMidMeridianStrandJetty.done) (Area.above ChartMidMeridianStrandLead.done ChartMidMeridianStrandDock.done)))

end Chart.First.Inland.ChartMidDispatchMeridianReef
end N18.Interpolation.LabelLaw.Ball
