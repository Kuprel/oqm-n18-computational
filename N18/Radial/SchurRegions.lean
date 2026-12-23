import N18.Radial.SchurBounds

namespace N18.Interpolation.Schur
open MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A common coefficient for individual sections gives a coefficient
for the entire angular region after multiplying by its measure. -/
theorem combine_sections {x f : X → ℝ} {r : ℝ} (hx : Integrable x μ) (hf : Integrable f μ)
    (bound : ∀ᵐ i ∂μ, (x i)^2 ≤ r*(2*f i)) :
    (∫ i, x i ∂μ)^2 ≤ μ.real univ*r*(2*∫ i, f i ∂μ) := by
  by_cases h0 : μ = 0
  · subst μ
    simp
  have : NeZero μ := ⟨h0⟩
  let w := μ.real univ
  let s := ∫ i, x i ∂μ
  have hw : 0 < w := measureReal_univ_pos
  have linear : ∀ᵐ i ∂μ, 2*s*w*x i - s^2 ≤ (2*r*w^2)*f i := by
    filter_upwards [bound] with i hi
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg w), sq_nonneg (w*x i-s)]
  have h := integral_mono_ae ((hx.const_mul (2*s*w)).sub
    (integrable_const (s^2))) (hf.const_mul (2*r*w^2)) linear
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hx.const_mul _) (integrable_const (s^2)), integral_const,
    integral_const_mul,integral_const_mul,smul_eq_mul] at h
  change 2*s*w*s - w*s^2 ≤ 2*r*w^2*(∫ i, f i ∂μ) at h
  apply (mul_le_mul_iff_right₀ hw).mp
  change w*s^2 ≤ w*(w*r*(2*∫ i, f i ∂μ))
  linarith only [h]

theorem combine_surplus {x f : X → ℝ} {z p : ℝ}
    (hx : Integrable x μ) (hf : Integrable f μ)
    (bound : ∀ᵐ i ∂μ, 2*(x i*p - f i) ≤ z*p^2) :
    2*((∫ i, x i ∂μ)*p - ∫ i, f i ∂μ) ≤ μ.real univ*z*p^2 := by
  have h := integral_mono_ae (((hx.mul_const p).sub hf).const_mul 2)
    (integrable_const (z*p^2)) bound
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub (hx.mul_const p) hf, integral_mul_const,
    integral_const,smul_eq_mul] at h
  linarith only [h]

/-- Finite angular partition with general measurable sections inside
each cell. The row and column comparisons need only be verified on
the finite partition. -/
theorem angular {I J : Type} [Fintype I] [Fintype J]
    (μL : I → Measure X) (μR : J → Measure X)
    [∀ i, IsFiniteMeasure (μL i)] [∀ j, IsFiniteMeasure (μR j)]
    (x f : I → X → ℝ) (y g : J → X → ℝ)
    {A : I → I → ℝ} {B : I → J → ℝ} {p r : I → ℝ} {q z : J → ℝ}
    (ha : ∀ i k, 0 ≤ A i k) (hs : ∀ i k, A i k = A k i)
    (hb : ∀ i j, 0 ≤ B i j) (hp : ∀ i, 0 < p i)
    (hr : ∀ i, 0 ≤ r i) (hz : ∀ j, 0 ≤ z j)
    (row : ∀ i, (∑ k, A i k * ((μL k).real univ*r k*p k)) +
      (∑ j, B i j * ((μR j).real univ*z j) * q j) ≤ p i)
    (col : ∀ j, (∑ i, B i j * ((μL i).real univ*r i*p i)) ≤ q j)
    (hx : ∀ i, Integrable (x i) (μL i)) (hf : ∀ i, Integrable (f i) (μL i))
    (hy : ∀ j, Integrable (y j) (μR j)) (hg : ∀ j, Integrable (g j) (μR j))
    (hn : ∀ i, 0 ≤ᵐ[μL i] f i)
    (cost : ∀ i, ∀ᵐ t ∂(μL i), (x i t)^2 ≤ r i*(2*f i t))
    (gain : ∀ j, ∀ᵐ t ∂(μR j),
        2*(y j t*(∑ i, B i j*(∫ s, x i s ∂(μL i))) - g j t) ≤
          z j*(∑ i, B i j*(∫ s, x i s ∂(μL i)))^2) :
    (∑ i, ∑ k, A i k*(∫ t, x i t ∂(μL i))*(∫ t, x k t ∂(μL k)))/2 +
    (∑ j, (∫ t, y j t ∂(μR j))*(∑ i, B i j*(∫ s, x i s ∂(μL i)))) ≤
      (∑ i, ∫ t, f i t ∂(μL i)) + ∑ j, ∫ t, g j t ∂(μR j) := by
  exact mixed (w := fun i => (μL i).real univ*r i)
    (z := fun j => (μR j).real univ*z j) (q := q)
    ha hs hb hp (fun i => mul_nonneg measureReal_nonneg (hr i))
    (fun j => mul_nonneg measureReal_nonneg (hz j)) row col
    (fun i => integral_nonneg_of_ae (hn i))
    (fun i => combine_sections (hx i) (hf i) (cost i))
    (fun j => combine_surplus (hy j) (hg j) (gain j))

end
end N18.Interpolation.Schur
