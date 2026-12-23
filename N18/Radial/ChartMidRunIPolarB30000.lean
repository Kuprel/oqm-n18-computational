import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH30000T990000
import N18.Radial.ChartMidCheckIH30000T994371
import N18.Radial.ChartMidCheckIH30000T997497
import N18.Radial.ChartMidCheckIH30000T999374
import N18.Radial.ChartMidCheckIH30000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iPolarB30000 : Run false true 2500 8500 30000 500 [990000, 994371, 997497, 999374, 1000000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T990000.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T994371.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T997497.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T999374.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T1000000.check2
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
