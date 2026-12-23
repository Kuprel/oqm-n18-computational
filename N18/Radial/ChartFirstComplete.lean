import N18.Radial.ChartFirstBlocks
import N18.Radial.ChartInnerFirst
import N18.Radial.ChartOuterFirst

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


open Series

def InnerComplete : Prop :=
  Complete innerEngine innerFirst_0 763 569 ∧
  Complete innerEngine innerFirst_1 763 524 ∧
  Complete innerEngine innerFirst_2 691 460 ∧
  Complete innerEngine innerFirst_3 636 366 ∧
  Complete innerEngine innerFirst_4 604 300 ∧
  Complete innerEngine innerFirst_5 763 569 ∧
  Complete innerEngine innerFirst_6 763 524 ∧
  Complete innerEngine innerFirst_7 691 460 ∧
  Complete innerEngine innerFirst_8 636 366 ∧
  Complete innerEngine innerFirst_9 604 300 ∧
  Complete innerEngine innerFirst_10 691 460 ∧
  Complete innerEngine innerFirst_11 636 366 ∧
  Complete innerEngine innerFirst_12 604 300 ∧
  Complete innerEngine innerFirst_13 107 569 ∧
  Complete innerEngine innerFirst_14 107 524 ∧
  Complete innerEngine innerFirst_15 107 460 ∧
  Complete innerEngine innerFirst_16 107 366 ∧
  Complete innerEngine innerFirst_17 107 300

theorem InnerComplete.valid (h : InnerComplete) : Curvature.InnerFirst := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := h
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

def OuterComplete : Prop :=
  Complete outerEngine outerFirst_0 516 271 ∧
  Complete outerEngine outerFirst_1 516 271 ∧
  Complete outerEngine outerFirst_2 92 265 ∧
  Complete outerEngine outerFirst_3 92 265

theorem OuterComplete.valid (h : OuterComplete) : Curvature.OuterFirst := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using h0.outer
  · simpa only [Nat.cast_ofNat] using h1.outer
  · simpa only [Nat.cast_ofNat] using h2.outer
  · simpa only [Nat.cast_ofNat] using h3.outer

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
