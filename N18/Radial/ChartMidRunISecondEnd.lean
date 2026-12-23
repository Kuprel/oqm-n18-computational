import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIL60000T977012
import N18.Radial.ChartMidCheckIL60000T984167
import N18.Radial.ChartMidCheckIL60000T990000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iSecondEnd : Run false false 2000 2500 60000 2100 [977012, 984167, 990000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T977012.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T984167.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T990000.check1
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
