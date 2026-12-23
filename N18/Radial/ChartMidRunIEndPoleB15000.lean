import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH15000T990000
import N18.Radial.ChartMidCheckIH15000T992341
import N18.Radial.ChartMidCheckIH15000T994371
import N18.Radial.ChartMidCheckIH15000T996090
import N18.Radial.ChartMidCheckIH15000T997497
import N18.Radial.ChartMidCheckIH15000T998592
import N18.Radial.ChartMidCheckIH15000T999374
import N18.Radial.ChartMidCheckIH15000T999843
import N18.Radial.ChartMidCheckIH15000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iEndPoleB15000 : Run false true 8500 9000 15000 2050 [990000, 992341, 994371, 996090, 997497, 998592, 999374, 999843, 1000000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T990000.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T992341.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T994371.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T996090.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T997497.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T998592.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T999374.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T999843.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T1000000.check2
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
