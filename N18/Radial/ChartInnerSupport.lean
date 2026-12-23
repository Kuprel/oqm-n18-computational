import N18.Radial.ChartCurvatureRanges

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Real Chord Mesh Pay N18.Interpolation.LabelLaw.Ball.Offers


variable {X : Ball.Data} {T : Profile} {E : Set Table} {a b i j : ℕ} {L : ℚ} {s : Sweep}
  (hx : Box.Matches X T) (he : MeasurableSet E)
  (ha : a ≤ 1000000) (hb : b ≤ 1000000) (h : s.Covers (profiles X Records.high))

include hx he ha hb h

theorem along_sweep (hc : i ≤ 70000) (hf : Fits s true (3/50) a b i i L) :
    Bounded (Middle.row high (3/50) highPairs E T (rad i)) L a b := by
  refine for_angles hx Box.high_match (by norm_num) he ha hb (small_rad hc) ?_
  have v := bound_of h hf
  simp only [Rat.cast_div,Rat.cast_ofNat] at v
  intro y
  exact v _ y (small_rad hc) ⟨le_rfl,le_rfl⟩

theorem across_sweep (hc : j ≤ 70000) (hf : Fits s false (3/50) a b i j L) :
    ∀ y ∈ Icc (angle a) (angle b),
      Support (fun c => Middle.row high (3/50) highPairs E T c y) L (rad i) (rad j) := by
  have l : -(1/2:ℝ) < rad i :=
    lt_of_lt_of_le (by norm_num : -(1/2:ℝ) < 0) (by unfold rad; positivity)
  have r : rad j < 1/2 := (rad_le hc).trans_lt (by norm_num [rad])
  refine for_biases hx Box.high_match (by norm_num) he ha hb l r ?_
  simpa only [bound,Rat.cast_div,Rat.cast_ofNat] using bound_of h hf

omit hx he ha hb h

def FineNodes (g : ℝ → ℝ → ℝ) (knots : List ℕ) :=
  Nodes (g 0) (1/1800) knots ∧
  Nodes (g (3/200)) (1/2050) knots ∧
  Nodes (g (3/100)) (1/2300) knots ∧
  Nodes (g (9/200)) (1/2600) knots ∧
  Nodes (g (3/50)) (1/4000) knots

def PoleNodes (g : ℝ → ℝ → ℝ) :=
  poleMargins (g 0) (-1/200000 - (4000/1000000)^2) ((990000,23000)::pole0) ∧
  poleMargins (g (3/200)) (-1/200000 - (7500/1000000)^2) ((990000,14400)::pole1) ∧
  poleMargins (g (3/100)) (-1/200000 - (6200/1000000)^2) ((990000,12500)::pole2) ∧
  poleMargins (g (9/200)) (-1/200000 - (6200/1000000)^2) ((990000,11200)::pole3) ∧
  poleMargins (g (3/50)) (-1/200000 - (7000/1000000)^2) ((990000,10700)::pole4)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
