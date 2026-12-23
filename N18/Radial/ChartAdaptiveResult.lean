import N18.Radial.ChartAdaptivePanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Mesh Batch Chart.Lattice Fixed.Series Chart.Series


open Curvature

/-- Neighboring rectangles can choose different spatial grids if all
four corners of each rectangle use its chosen grid. -/
structure Prices : Prop where
  second : ∀ B ∈ innerLow.leaves, Done innerEngine 45000 85000 true B
  third : ∀ B ∈ innerMid.leaves, Done innerEngine 85000 150000 true B
  last : ∀ B ∈ innerLast.leaves, Done innerEngine 0 100000 false B

theorem Prices.valid (p : Prices) (f : InnerFirst) (m : InnerNodes) :
    InnerTests := by
  refine ⟨f.margins,?_,?_,m.valid,?_⟩
  · have h := upper Engine.inner p.second
    rw [show rad 45000 = 9/200 by norm_num [rad],show rad 85000 = 17/200 by norm_num [rad]] at h
    simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h
  · have h := upper Engine.inner p.third
    rw [show rad 85000 = 17/200 by norm_num [rad],show rad 150000 = 3/20 by norm_num [rad]] at h
    simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h
  · have h := lower Engine.inner p.last
    rw [show rad 100000 = 1/10 by norm_num [rad]] at h
    simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h

theorem by_prices (si : Offers.byCells) (so : Bridge.smallChecks)
    (fi : InnerFirst) (fo : OuterFirst) (mi : InnerNodes) (mo : OuterNodes)
    (pi : Prices) (po : OuterPrices)
    {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  by_series si (pi.valid fi mi) so (po.valid fo mo) hp hq

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
