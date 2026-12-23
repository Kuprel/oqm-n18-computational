import N18.Radial.ChartMidStitch
import N18.Radial.ChartMidCheckIH60000T1000000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem iPolarTip : Run false true 2500 8500 60000 2220 [1000000] := by
  refine Run.next ?_ ?_
  · simpa only [Nat.cast_ofNat] using IH60000T1000000.check2
  exact Run.empty

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated
