import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH0T990000
import N18.Radial.ChartMidCheckIH0T994371
import N18.Radial.ChartMidCheckIH0T997497
import N18.Radial.ChartMidCheckIH0T999374
import N18.Radial.ChartMidCheckIH0T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iPolarB0 : Run false true 2500 8500 0 500 [990000, 994371, 997497, 999374, 1000000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T990000.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T994371.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T997497.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T999374.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T1000000.check2
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
