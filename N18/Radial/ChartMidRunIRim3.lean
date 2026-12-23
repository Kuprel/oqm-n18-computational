import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH45000T990000
import N18.Radial.ChartMidCheckIH45000T992341
import N18.Radial.ChartMidCheckIH45000T994371
import N18.Radial.ChartMidCheckIH45000T996090
import N18.Radial.ChartMidCheckIH45000T997497
import N18.Radial.ChartMidCheckIH45000T998592
import N18.Radial.ChartMidCheckIH45000T999374
import N18.Radial.ChartMidCheckIH45000T999843
import N18.Radial.ChartMidCheckIH45000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iRim3 : Rim 1500 2000 45000 6200 [(990000,11200),(992341,11200),(994371,11200),(996090,11200),(997497,11200),(998592,11200),(999374,11200),(999843,11200),(1000000,11200)] := by
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T990000.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T992341.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T994371.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T996090.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T997497.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T998592.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T999374.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T999843.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH45000T1000000.check0
  exact Rim.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
