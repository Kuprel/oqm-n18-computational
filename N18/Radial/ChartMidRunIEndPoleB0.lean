import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH0T990000
import N18.Radial.ChartMidCheckIH0T992341
import N18.Radial.ChartMidCheckIH0T994371
import N18.Radial.ChartMidCheckIH0T996090
import N18.Radial.ChartMidCheckIH0T997497
import N18.Radial.ChartMidCheckIH0T998592
import N18.Radial.ChartMidCheckIH0T999374
import N18.Radial.ChartMidCheckIH0T999843
import N18.Radial.ChartMidCheckIH0T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iEndPoleB0 : Run false true 8500 9000 0 1800 [990000, 992341, 994371, 996090, 997497, 998592, 999374, 999843, 1000000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T990000.check3
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T992341.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T994371.check3
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T996090.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T997497.check3
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T998592.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T999374.check3
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T999843.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH0T1000000.check3
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
