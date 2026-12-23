import N18.Radial.ChartTinyArchCruise

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Cruise
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def marchPath64 : List RunRow := [135,200,310,460].map fun b => row b 4 36 18 1


theorem march64 : (policy (64) (66)).check (90) (460) marchPath64 = true := by native_decide

theorem march66 : (policy (66) (68)).check (90) (460) marchPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
