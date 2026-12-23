import N18.Radial.ChartMidDispatchMeridianQuince
import N18.Radial.ChartMidMeridianPortQuillA
import N18.Radial.ChartMidMeridianPortQuillB
import N18.Radial.ChartMidMeridianPortQuillC
import N18.Radial.ChartMidMeridianPortQuillD
import N18.Radial.ChartMidMeridianPortQuillE
import N18.Radial.ChartMidMeridianPortQuestA
import N18.Radial.ChartMidMeridianPortQuestB
import N18.Radial.ChartMidMeridianPortQuestC
import N18.Radial.ChartMidMeridianPortQuestD
import N18.Radial.ChartMidMeridianPortQuestE
import N18.Radial.ChartMidMeridianPortQuiltA
import N18.Radial.ChartMidMeridianPortQuiltB
import N18.Radial.ChartMidMeridianPortQuiltC
import N18.Radial.ChartMidMeridianPortQuiltD
import N18.Radial.ChartMidMeridianPortQuiltE
import N18.Radial.ChartMidMeridianPortQueenA
import N18.Radial.ChartMidMeridianPortQueenB
import N18.Radial.ChartMidMeridianPortQueenC
import N18.Radial.ChartMidMeridianPortQueenD
import N18.Radial.ChartMidMeridianPortQueenE

namespace N18.Interpolation.LabelLaw.Ball

namespace Chart.First.Inland.ChartMidDispatchMeridianQueen

theorem done : Area.Done 0 210330 6300 13000 :=
  (Area.above ChartMidDispatchMeridianQuince.done (Area.above (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortQuillA.done ChartMidMeridianPortQuillB.done) ChartMidMeridianPortQuillC.done) (Area.across ChartMidMeridianPortQuillD.done ChartMidMeridianPortQuillE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortQuestA.done ChartMidMeridianPortQuestB.done) ChartMidMeridianPortQuestC.done) (Area.across ChartMidMeridianPortQuestD.done ChartMidMeridianPortQuestE.done))) (Area.above (Area.across (Area.across (Area.across ChartMidMeridianPortQuiltA.done ChartMidMeridianPortQuiltB.done) ChartMidMeridianPortQuiltC.done) (Area.across ChartMidMeridianPortQuiltD.done ChartMidMeridianPortQuiltE.done)) (Area.across (Area.across (Area.across ChartMidMeridianPortQueenA.done ChartMidMeridianPortQueenB.done) ChartMidMeridianPortQueenC.done) (Area.across ChartMidMeridianPortQueenD.done ChartMidMeridianPortQueenE.done)))))

end Chart.First.Inland.ChartMidDispatchMeridianQueen
end N18.Interpolation.LabelLaw.Ball
