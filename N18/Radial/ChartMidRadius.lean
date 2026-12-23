import N18.Radial.ChartMidSecond

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → V n} {G : Rect n n} {U : Rect n k} {b : V n} {L R : ℝ}

def center (z b : V n) : V n := fun i => z i/2 - b i

theorem center_dot (z b y : V n) : inner (center z b) y = inner z y / 2 - inner b y := by
  simp only [inner,center,sub_mul,Finset.sum_sub_distrib,div_mul_eq_mul_div,Finset.sum_div]

theorem radius_bound (hf : Finite μ f) (g : Second μ f G) (hm : μ.real Set.univ = 4)
    (hl : 0 ≤ L) (hs : 0 ≤ R) (hL : ∀ i, ∑ j, |image G U i j| ≤ L)
    (he : normSq (pull U (center (vecInt μ f Set.univ) b)) + L ≤ R^2)
    (hh : 4 * normSq (pull U (center (vecInt μ f Set.univ) b)) * L ≤
      (R^2 - normSq (pull U (center (vecInt μ f Set.univ) b)) - L)^2)
    {B : Set Ω} (hb : MeasurableSet B) :
    Real.sqrt (normSq (pull U (vecInt μ f B - b))) ≤ R := by
  obtain ⟨u,hu,h⟩ := aligned (pull U (vecInt μ f B - b))
  let v := act U u
  have hn : ((∫ x in B, inner (f x) v ∂μ) - (∫ x, inner (f x) v ∂μ)/2)^2 ≤ L := by
    have t := centered (hf.dot v) (g.dot_int v) hm hb
    dsimp only [v] at t
    rw [g.dot_sq,← image_cross] at t
    exact t.trans ((gershgorin (image_symm g.symmetry U) hL u).trans
      (mul_le_of_le_one_right hl hu))
  have h₀ := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_sq_eq_abs] at h₀
  have h₁ := (le_abs_self _).trans h₀
  have h₂ := unit_dot u (pull U (center (vecInt μ f Set.univ) b)) hu
  rw [← commute,center_dot,hf.eval,Measure.restrict_univ] at h₂
  rw [← commute,sub_dot,hf.eval] at h
  have h₃ := radii hl (normSq_nonneg _) hs he hh
  dsimp only [v] at h₁
  linarith only [h₁,h₂,h,h₃]

end Moment
end
end N18.Interpolation.Shells
