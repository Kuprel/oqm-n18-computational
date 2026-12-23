import N18.Radial.ChartSeriesPrices
import N18.Radial.ChartInnerFirst
import N18.Radial.ChartInnerMiddle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Series Batch N18.Interpolation.LabelLaw.Ball.Offers


theorem InnerPrices.valid (p : InnerPrices) (f : InnerFirst) (m : InnerNodes) :
    InnerTests := by
  refine ⟨f.margins,?_,?_,m.valid,?_⟩
  · have h := Engine.inner.upper p.second
    rw [show Mesh.rad 45000 = 9/200 by norm_num [Mesh.rad],
        show Mesh.rad 85000 = 17/200 by norm_num [Mesh.rad]] at h
    simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h
  · have h := Engine.inner.upper p.third
    rw [show Mesh.rad 85000 = 17/200 by norm_num [Mesh.rad],
        show Mesh.rad 150000 = 3/20 by norm_num [Mesh.rad]] at h
    simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h
  · have h := Engine.inner.lower p.last
    rw [show Mesh.rad 100000 = 1/10 by norm_num [Mesh.rad]] at h
    simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h

theorem by_nodes (si : Offers.byCells) (so : Bridge.smallChecks)
    (fi : InnerFirst) (fo : OuterFirst) (mi : InnerNodes) (mo : OuterNodes)
    (pi : InnerPrices) (po : OuterPrices)
    {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  by_series si (pi.valid fi mi) so (po.valid fo mo) hp hq

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
