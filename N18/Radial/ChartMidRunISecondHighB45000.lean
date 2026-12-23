import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH45000T990000
import N18.Radial.ChartMidCheckIH45000T994371
import N18.Radial.ChartMidCheckIH45000T997497
import N18.Radial.ChartMidCheckIH45000T999374
import N18.Radial.ChartMidCheckIH45000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iSecondHighB45000 : Run false true 2000 2500 45000 1250 [990000, 994371, 997497, 999374, 1000000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T990000.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T994371.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T997497.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T999374.check1
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T1000000.check1
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
