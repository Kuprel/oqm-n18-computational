import N18.Radial.ChartOuterFirst
import N18.Radial.ChartFastBlocks

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Series Batch N18.Interpolation.LabelLaw.Ball.Offers


structure InnerPrices : Prop where
  second : innerEngine.Upper innerLow 45000 85000
  third : innerEngine.Upper innerMid 85000 150000
  last : innerEngine.Lower innerLast 100000

structure OuterPrices : Prop where
  second : outerEngine.Upper outerLow 45000 150000
  last : outerEngine.Lower outerLast 100000

theorem OuterPrices.valid (p : OuterPrices) (f : OuterFirst) (m : OuterNodes) :
    OuterTests := by
  refine ⟨f.margins,?_,m.valid,?_⟩
  · have h := Engine.outer.upper p.second
    rw [show Mesh.rad 45000 = 9/200 by norm_num [Mesh.rad],
        show Mesh.rad 150000 = 3/20 by norm_num [Mesh.rad]] at h
    simpa only [outerEngine,Rat.cast_div,Rat.cast_ofNat] using h
  · have h := Engine.outer.lower p.last
    rw [show Mesh.rad 100000 = 1/10 by norm_num [Mesh.rad]] at h
    simpa only [outerEngine,Rat.cast_div,Rat.cast_ofNat] using h

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
