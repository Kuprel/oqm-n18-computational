import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIL60000T0
import N18.Radial.ChartMidCheckIL60000T36639
import N18.Radial.ChartMidCheckIL60000T73230
import N18.Radial.ChartMidCheckIL60000T109721
import N18.Radial.ChartMidCheckIL60000T146066
import N18.Radial.ChartMidCheckIL60000T182214
import N18.Radial.ChartMidCheckIL60000T218118
import N18.Radial.ChartMidCheckIL60000T253729
import N18.Radial.ChartMidCheckIL60000T288999
import N18.Radial.ChartMidCheckIL60000T323881
import N18.Radial.ChartMidCheckIL60000T358328
import N18.Radial.ChartMidCheckIL60000T392294
import N18.Radial.ChartMidCheckIL60000T425733
import N18.Radial.ChartMidCheckIL60000T458600

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iQuarterBaseB60000 : Run false false 2500 3000 60000 1250 [0, 36639, 73230, 109721, 146066, 182214, 218118, 253729, 288999, 323881, 358328, 392294, 425733, 458600] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T0.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T36639.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T73230.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T109721.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T146066.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T182214.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T218118.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T253729.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T288999.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T323881.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T358328.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T392294.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T425733.check2
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IL60000T458600.check3
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
