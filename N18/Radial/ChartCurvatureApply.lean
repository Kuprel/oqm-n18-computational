import N18.Radial.ChartCurvatureSweepProof
import N18.Radial.ChartCurvatureSegments

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Chord Real N18.Interpolation.LabelLaw.Ball.Offers


/-- Turn the checked rectangles in sine coordinates into support inequalities
on arbitrary subintervals of the angle and bias charts. -/
theorem angle_range {a b : ℕ} {y : ℝ} (hab : a ≤ 1000000) (hb : b ≤ 1000000)
    (hy : y ∈ Icc (angle a) (angle b)) :
    sin y ∈ Icc (Mesh.rad a) (Mesh.rad b) ∧ 0 ≤ cos y := by
  have h0 : -(π/2) ≤ angle a := neg_pi_div_two_le_arcsin _
  have h1 : angle b ≤ π/2 := arcsin_le_pi_div_two _
  have l := h0.trans hy.1
  have r := hy.2.trans h1
  have eq (i : ℕ) (hi : i ≤ 1000000) : sin (angle i) = Mesh.rad i := by
    have h : (i:ℝ) ≤ 1000000 := by exact_mod_cast hi
    apply sin_arcsin <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  refine ⟨⟨?_,?_⟩,cos_nonneg_of_mem_Icc ⟨by linarith only [l],r⟩⟩
  · rw [← eq _ hab]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0]) r hy.1
  · rw [← eq _ hb]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [l]) h1 hy.2

variable {B T : Ball.Data} {P Q : Profile} {ps : List Patch} {E : Set Table}
    {d c u v K L : ℝ} {a b : ℕ}
    (hB : Box.Matches B P) (hT : Box.Matches T Q)
    (hd : d ≠ 0) (hE : MeasurableSet E) (ha : a ≤ 1000000) (hb : b ≤ 1000000)

include hB hT hd hE ha hb

theorem for_angles (hc : |c| < 1)
    (h : ∀ y : ℝ, sin y ∈ Icc (Mesh.rad a) (Mesh.rad b) → 0 ≤ cos y →
      bill (profiles B T) true d c y ≤ L) :
    Bounded (Middle.row Q d ps E P c) L a b := by
  intro l r hl _ hr
  have f := fun y (hy : y ∈ Icc l r) => angle_range ha hb
    (show y ∈ Icc (angle a) (angle b) from ⟨hl.trans hy.1,hy.2.trans hr⟩)
  exact angle_support hB hT hd ps hE hc (fun y hy => (f y hy).2)
    (fun y hy => h y (f y hy).1 (f y hy).2)

theorem for_biases (hu : -(1/2:ℝ) < u) (hv : v < 1/2)
    (h : ∀ c y : ℝ, |c| < 1 → c ∈ Icc u v →
      sin y ∈ Icc (Mesh.rad a) (Mesh.rad b) → 0 ≤ cos y →
        bill (profiles B T) false d c y ≤ K) :
    ∀ y ∈ Icc (angle a) (angle b), Support (fun z => Middle.row Q d ps E P z y) K u v := by
  intro y hy
  obtain ⟨ht,hs⟩ := angle_range ha hb hy
  apply bias_support hB hT hd ps hE hs hu hv
  intro z hz
  exact h z y (by rw [abs_lt]; constructor <;> linarith only [hu,hv,hz.1,hz.2]) hz ht hs

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
