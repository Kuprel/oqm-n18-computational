import N18.Radial.ChartCurvatureApply
import N18.Radial.ChartCurvatureOuterMain
import N18.Radial.ChartCurvatureOuterPole

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Chord Real N18.Interpolation.LabelLaw.Ball.Offers


variable {E : Set Table}

theorem regular_matches : Box.Matches Records.low Middle.regular :=
  Box.matches_profile Records.low_transforms Records.low_fields

theorem polar_matches : Box.Matches Records.polar Middle.polar :=
  Box.matches_profile Records.polar_transforms Records.polar_fields

namespace OuterMain

theorem at_bias (hE : MeasurableSet E) {c : ℚ} (hc : c ∈ endpoints) (h : |(c:ℝ)| < 1) :
    Bounded (Middle.row wide (7/100) outerPairs E Middle.regular c) (271/100) 0 990000 := by
  refine for_angles regular_matches Box.wide_match (by norm_num) hE (by decide) (by decide) h ?_
  have a := angle hc
  unfold Sweep.Covers at a
  simp only [along,config,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero] at a
  intro y ht hy
  rw [show Mesh.rad 0 = 0 by norm_num [Mesh.rad],
    show Mesh.rad 990000 = 99/100 by norm_num [Mesh.rad]] at ht
  exact a c y h ⟨le_rfl,le_rfl⟩ ht hy

theorem between (hE : MeasurableSet E) :
    ∀ y ∈ Icc (Chord.angle 0) (Chord.angle 990000),
      Support (fun c => Middle.row wide (7/100) outerPairs E Middle.regular c y) (516/100) (3/50) (7/100) := by
  refine for_biases regular_matches Box.wide_match (by norm_num) hE (by decide) (by decide)
    (by norm_num) (by norm_num) ?_
  have a := bias
  unfold Sweep.Covers at a
  simp only [config,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero] at a
  intro c y hc h ht hy
  rw [show Mesh.rad 0 = 0 by norm_num [Mesh.rad],
    show Mesh.rad 990000 = 99/100 by norm_num [Mesh.rad]] at ht
  exact a c y hc h ht hy

theorem filled (hE : MeasurableSet E)
    (left : Nodes (Middle.row wide (7/100) outerPairs E Middle.regular (3/50)) (1/5100) (0::fineLow))
    (right : Nodes (Middle.row wide (7/100) outerPairs E Middle.regular (7/100)) (1/5100) (0::fineLow)) :
    Middle.Outer (Middle.row wide (7/100) outerPairs E Middle.regular) 0 990000 fineLow
      (516/100) (271/100) (1/5100) := by
  refine ⟨left,right,?_,?_,between hE⟩
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using
      at_bias hE (c:=3/50) (by norm_num [endpoints]) (by norm_num)
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using
      at_bias hE (c:=7/100) (by norm_num [endpoints]) (by norm_num)

end OuterMain

namespace OuterPole

theorem at_bias (hE : MeasurableSet E) {c : ℚ} (hc : c ∈ endpoints) (h : |(c:ℝ)| < 1) :
    Bounded (Middle.row wide (7/100) outerPairs E Middle.polar c) (265/100) 990000 1000000 := by
  refine for_angles polar_matches Box.wide_match (by norm_num) hE (by decide) (by decide) h ?_
  have a := angle hc
  unfold Sweep.Covers at a
  simp only [along,config,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at a
  intro y ht hy
  rw [show Mesh.rad 1000000 = 1 by norm_num [Mesh.rad],
    show Mesh.rad 990000 = 99/100 by norm_num [Mesh.rad]] at ht
  exact a c y h ⟨le_rfl,le_rfl⟩ ht hy

theorem between (hE : MeasurableSet E) :
    ∀ y ∈ Icc (Chord.angle 990000) (Chord.angle 1000000),
      Support (fun c => Middle.row wide (7/100) outerPairs E Middle.polar c y) (92/100) (3/50) (7/100) := by
  refine for_biases polar_matches Box.wide_match (by norm_num) hE (by decide) (by decide)
    (by norm_num) (by norm_num) ?_
  have a := bias
  unfold Sweep.Covers at a
  simp only [config,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at a
  intro c y hc h ht hy
  rw [show Mesh.rad 1000000 = 1 by norm_num [Mesh.rad],
    show Mesh.rad 990000 = 99/100 by norm_num [Mesh.rad]] at ht
  exact a c y hc h ht hy

theorem filled (hE : MeasurableSet E)
    (left : Nodes (Middle.row wide (7/100) outerPairs E Middle.polar (3/50)) (1/6500) (990000::fineHigh))
    (right : Nodes (Middle.row wide (7/100) outerPairs E Middle.polar (7/100)) (1/6500) (990000::fineHigh)) :
    Middle.Outer (Middle.row wide (7/100) outerPairs E Middle.polar) 990000 1000000 fineHigh
      (92/100) (265/100) (1/6500) := by
  refine ⟨left,right,?_,?_,between hE⟩
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using
      at_bias hE (c:=3/50) (by norm_num [endpoints]) (by norm_num)
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using
      at_bias hE (c:=7/100) (by norm_num [endpoints]) (by norm_num)

end OuterPole

/-- The remaining middle-cut obligations for the outer parameter range.
The two charts each have their own test at tilt 0.99. -/
def OuterNodes : Prop :=
  ∀ E, MeasurableSet E → NorthSize.q (northTag ⁻¹' E) ∈ Icc (3/20) (9/10) →
    ∀ c ∈ ([3/50,7/100] : List ℝ),
    Nodes (Middle.row wide (7/100) outerPairs E Middle.regular c) (1/5100) (0::fineLow) ∧
    Nodes (Middle.row wide (7/100) outerPairs E Middle.polar c) (1/6500) (990000::fineHigh)

theorem OuterNodes.valid (h : OuterNodes) :
    Middle.Data Middle.OuterGrid wide (7/100) outerPairs := by
  intro E hE he
  have a := h E hE he _ List.mem_cons_self
  have b := h E hE he _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨OuterMain.filled hE a.1 b.1,OuterPole.filled hE a.2 b.2⟩

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
