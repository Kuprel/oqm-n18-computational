import N18.Radial.ChartBalanceCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)


open N18.Interpolation.LabelLaw.Ball.Offers (highPairs outerPairs)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem verified : fullCheck = true := by native_decide

theorem inner (u : Chart.Series.Cell) : Covers (source u) Records.high (3/50) highPairs :=
  (fullCheck_ok verified u).1

theorem outer (u : Chart.Series.Cell) : Covers (source u) Records.outer (7/100) outerPairs :=
  (fullCheck_ok verified u).2

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
