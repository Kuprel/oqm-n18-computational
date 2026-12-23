import N18.Radial.ChartTinyParameters

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

namespace Sliver

set_option maxRecDepth 8192

theorem checked :
    FastCheck.evaluate Records.high highPairs 0 (1/30000) setup = true := by
  native_decide

end Sliver

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
