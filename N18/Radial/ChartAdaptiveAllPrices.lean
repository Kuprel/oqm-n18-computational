import N18.Radial.ChartAdaptiveLowJoined
import N18.Radial.ChartAdaptiveMidJoined
import N18.Radial.ChartAdaptiveInnerInputs
import N18.Radial.ChartFirstInner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Curvature


theorem completePrices : LowAndMid :=
  ⟨innerLowComplete, innerMidComplete⟩

theorem innerPrices : Prices := completePrices.prices

theorem sectorPrices : Sector.Prices :=
  ⟨fun B h => Sector.ofDone (innerLowComplete B h),
   fun B h => Sector.ofDone (innerMidComplete B h)⟩

theorem innerLarge : InnerTests :=
  innerPrices.valid First.BlockInner.result Mid.Generated.innerNodes

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
