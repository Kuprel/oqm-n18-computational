import N18.Radial.ChartOuterComplete
import N18.Radial.ChartMidSelectedRange
import N18.Radial.ChartAdaptiveLastJoined

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Mesh Batch Chart.Lattice Fixed.Series Chart.Series Curvature


/-- The high prices and all middle cuts are independent of this choice. -/
structure LowAndMid : Prop where
  low : ∀ B ∈ innerLow.leaves, Done innerEngine 45000 85000 true B
  mid : ∀ B ∈ innerMid.leaves, Done innerEngine 85000 150000 true B

theorem LowAndMid.prices (p : LowAndMid) : Prices :=
  ⟨p.low, p.mid, innerLastComplete⟩

theorem through535 (s : Offers.byCells) (f : InnerFirst) (r : LowAndMid)
    {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  by_prices s smallComplete f First.BlockOuter.result Mid.Generated.innerNodes
    Mid.Generated.outerNodes r.prices outerPrices hp hq

theorem selectedThrough535 (s : Sector.Small) (f : First.Selected) (r : Sector.Prices)
    {p : ℝ} (hp : 201/400 < p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  Mid.Generated.selectedThrough535 s f r smallComplete hp hq


end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
