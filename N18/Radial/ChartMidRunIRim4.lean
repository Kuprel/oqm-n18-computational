import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH60000T990000
import N18.Radial.ChartMidCheckIH60000T992341
import N18.Radial.ChartMidCheckIH60000T994371
import N18.Radial.ChartMidCheckIH60000T996090
import N18.Radial.ChartMidCheckIH60000T997497
import N18.Radial.ChartMidCheckIH60000T998592
import N18.Radial.ChartMidCheckIH60000T999374
import N18.Radial.ChartMidCheckIH60000T999843
import N18.Radial.ChartMidCheckIH60000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iRim4 : Rim 1500 2000 60000 7000 [(990000,10700),(992341,10700),(994371,10700),(996090,10700),(997497,10700),(998592,10700),(999374,10700),(999843,10700),(1000000,10700)] := by
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T990000.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T992341.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T994371.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T996090.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T997497.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T998592.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T999374.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T999843.check0
  refine Rim.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T1000000.check0
  exact Rim.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
