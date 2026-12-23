import N18.Radial.ChartMomentIntegral

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem centered {g : Ω → ℝ} (h : Integrable g μ) (h2 : Integrable (fun y => g y ^ 2) μ)
    (hm : μ.real univ = 4) {B : Set Ω} (hb : MeasurableSet B) :
    ((∫ y in B, g y ∂μ) - (∫ y, g y ∂μ)/2)^2 ≤ ∫ y, g y ^ 2 ∂μ := by
  let r := (∫ y in B, g y ∂μ) - (∫ y, g y ∂μ)/2
  have hg := h.indicator hb
  have e : (∫ y, (2*r)*B.indicator g y - r*g y ∂μ) ≤
      ∫ y, g y ^ 2 + r^2/4 ∂μ := by
    refine integral_mono ((hg.const_mul (2*r)).sub (h.const_mul r))
      (h2.add (integrable_const _)) ?_
    intro y
    dsimp only
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      linarith only [sq_nonneg (g y - r/2)]
    · rw [indicator_of_notMem hy]
      linarith only [sq_nonneg (g y + r/2)]
  rw [integral_sub (hg.const_mul (2*r)) (h.const_mul r),integral_const_mul,
    integral_const_mul,integral_indicator hb,integral_add h2 (integrable_const _),
    integral_const,hm,smul_eq_mul] at e
  dsimp [r] at e
  linarith only [e]

omit [IsFiniteMeasure μ] in
theorem dot_sq (x y : V n) : inner x y ^ 2 ≤ normSq x * normSq y :=
  Finset.sum_mul_sq_le_sq_mul_sq _ x y

omit [IsFiniteMeasure μ] in
theorem unit_dot (x y : V n) (hx : normSq x ≤ 1) :
    inner x y ≤ Real.sqrt (normSq y) := by
  refine le_trans (le_abs_self _) ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((dot_sq x y).trans (mul_le_of_le_one_left (normSq_nonneg _) hx))

omit [IsFiniteMeasure μ] in
theorem radii {s l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (he : h+l ≤ s^2) (hg : 4*h*l ≤ (s^2-h-l)^2) :
    Real.sqrt l + Real.sqrt h ≤ s := by
  have a := Real.sq_sqrt hl
  have b := Real.sq_sqrt hh
  have p : 2 * Real.sqrt h * Real.sqrt l ≤ s^2-h-l := by
    have r : (2 * Real.sqrt h * Real.sqrt l)^2 ≤ (s^2-h-l)^2 := by
      rw [mul_pow,mul_pow,a,b]
      linarith only [hg]
    nlinarith only [r,he]
  nlinarith only [p,a,b,hs]

end Moment
end
end N18.Interpolation.Shells
