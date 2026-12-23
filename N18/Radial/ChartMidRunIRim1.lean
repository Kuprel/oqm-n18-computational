import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH15000T990000
import N18.Radial.ChartMidCheckIH15000T992341
import N18.Radial.ChartMidCheckIH15000T994371
import N18.Radial.ChartMidCheckIH15000T996090
import N18.Radial.ChartMidCheckIH15000T997497
import N18.Radial.ChartMidCheckIH15000T998592
import N18.Radial.ChartMidCheckIH15000T999374
import N18.Radial.ChartMidCheckIH15000T999843
import N18.Radial.ChartMidCheckIH15000T999961
import N18.Radial.ChartMidCheckIH15000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iRim1 : Rim 1500 2000 15000 7500 [(990000,14400),(992341,14400),(994371,14400),(996090,14400),(997497,14400),(998592,14400),(999374,14400),(999843,14400),(999961,7800),(1000000,7800)] := by
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T990000.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T992341.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T994371.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T996090.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T997497.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T998592.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T999374.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T999843.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T999961.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH15000T1000000.check0
  exact Rim.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
