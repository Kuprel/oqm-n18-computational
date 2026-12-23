import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH30000T990000
import N18.Radial.ChartMidCheckIH30000T992341
import N18.Radial.ChartMidCheckIH30000T994371
import N18.Radial.ChartMidCheckIH30000T996090
import N18.Radial.ChartMidCheckIH30000T997497
import N18.Radial.ChartMidCheckIH30000T998592
import N18.Radial.ChartMidCheckIH30000T999374
import N18.Radial.ChartMidCheckIH30000T999843
import N18.Radial.ChartMidCheckIH30000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iRim2 : Rim 1500 2000 30000 6200 [(990000,12500),(992341,12500),(994371,12500),(996090,12500),(997497,12500),(998592,12500),(999374,12500),(999843,12500),(1000000,12500)] := by
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T990000.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T992341.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T994371.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T996090.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T997497.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T998592.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T999374.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T999843.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH30000T1000000.check0
  exact Rim.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
