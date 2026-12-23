import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIL60000T977012
import N18.Radial.ChartMidCheckIL60000T984167
import N18.Radial.ChartMidCheckIL60000T990000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iQuarterEnd : Run false false 2500 3000 60000 2020 [977012, 984167, 990000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T977012.check4
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T984167.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T990000.check2
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
