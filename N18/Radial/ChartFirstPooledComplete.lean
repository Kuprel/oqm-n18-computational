import N18.Radial.ChartFirstPooledBlocks

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Pool


open Series

theorem finishInner
    (h0 : Pool.Complete innerEngine innerFirst_0 763 569)
    (h1 : Pool.Complete innerEngine innerFirst_1 763 524)
    (h2 : Pool.Complete innerEngine innerFirst_2 691 460)
    (h3 : Pool.Complete innerEngine innerFirst_3 636 366)
    (h4 : Pool.Complete innerEngine innerFirst_4 604 300)
    (h5 : Pool.Complete innerEngine innerFirst_5 763 569)
    (h6 : Pool.Complete innerEngine innerFirst_6 763 524)
    (h7 : Pool.Complete innerEngine innerFirst_7 691 460)
    (h8 : Pool.Complete innerEngine innerFirst_8 636 366)
    (h9 : Pool.Complete innerEngine innerFirst_9 604 300)
    (h10 : Pool.Complete innerEngine innerFirst_10 691 460)
    (h11 : Pool.Complete innerEngine innerFirst_11 636 366)
    (h12 : Pool.Complete innerEngine innerFirst_12 604 300)
    (h13 : Pool.Complete innerEngine innerFirst_13 107 569)
    (h14 : Pool.Complete innerEngine innerFirst_14 107 524)
    (h15 : Pool.Complete innerEngine innerFirst_15 107 460)
    (h16 : Pool.Complete innerEngine innerFirst_16 107 366)
    (h17 : Pool.Complete innerEngine innerFirst_17 107 300) : Curvature.InnerFirst := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using h0.inner
  · simpa only [Nat.cast_ofNat] using h1.inner
  · simpa only [Nat.cast_ofNat] using h2.inner
  · simpa only [Nat.cast_ofNat] using h3.inner
  · simpa only [Nat.cast_ofNat] using h4.inner
  · simpa only [Nat.cast_ofNat] using h5.inner
  · simpa only [Nat.cast_ofNat] using h6.inner
  · simpa only [Nat.cast_ofNat] using h7.inner
  · simpa only [Nat.cast_ofNat] using h8.inner
  · simpa only [Nat.cast_ofNat] using h9.inner
  · simpa only [Nat.cast_ofNat] using h10.inner
  · simpa only [Nat.cast_ofNat] using h11.inner
  · simpa only [Nat.cast_ofNat] using h12.inner
  · simpa only [Nat.cast_ofNat] using h13.inner
  · simpa only [Nat.cast_ofNat] using h14.inner
  · simpa only [Nat.cast_ofNat] using h15.inner
  · simpa only [Nat.cast_ofNat] using h16.inner
  · simpa only [Nat.cast_ofNat] using h17.inner

theorem finishOuter
    (h0 : Pool.Complete outerEngine outerFirst_0 516 271)
    (h1 : Pool.Complete outerEngine outerFirst_1 516 271)
    (h2 : Pool.Complete outerEngine outerFirst_2 92 265)
    (h3 : Pool.Complete outerEngine outerFirst_3 92 265) : Curvature.OuterFirst := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using h0.outer
  · simpa only [Nat.cast_ofNat] using h1.outer
  · simpa only [Nat.cast_ofNat] using h2.outer
  · simpa only [Nat.cast_ofNat] using h3.outer

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
