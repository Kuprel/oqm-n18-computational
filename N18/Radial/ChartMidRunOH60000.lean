import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckOH60000T990000
import N18.Radial.ChartMidCheckOH60000T992341
import N18.Radial.ChartMidCheckOH60000T994371
import N18.Radial.ChartMidCheckOH60000T996090
import N18.Radial.ChartMidCheckOH60000T997497
import N18.Radial.ChartMidCheckOH60000T998592
import N18.Radial.ChartMidCheckOH60000T999374
import N18.Radial.ChartMidCheckOH60000T999843
import N18.Radial.ChartMidCheckOH60000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem oH60000 : Run true true 1500 9000 60000 6500 [990000, 992341, 994371, 996090, 997497, 998592, 999374, 999843, 1000000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T990000.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T992341.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T994371.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T996090.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T997497.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T998592.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T999374.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T999843.check0
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using OH60000T1000000.check0
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
