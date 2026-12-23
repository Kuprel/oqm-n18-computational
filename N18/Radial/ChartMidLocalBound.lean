import N18.Radial.ChartMidLocal

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


namespace Local

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → V n} {G : Rect n n} {A ε L : ℝ} {w p : V n} (h : Local μ f G w A ε)

include h

theorem square (hp : l1 p ≤ L) :
    (∫ x, inner (f x) p ^ 2 ∂μ) ≤ A * (cross G p p + ε*L^2) := by
  have g := (abs_le.mp (h.mixed p p)).2
  have t : A*ε*l1 p*l1 p ≤ A*ε*L*L := by
    have ha := h.area
    have he := h.error
    have hq := l1_nonneg p
    have h₀ := hq.trans hp
    gcongr
  simp only [sq]
  linarith only [g,t]

theorem linear (hp : l1 p ≤ L) (b : ℝ) :
    b * (∫ x, inner (f x) p ∂μ) ≤ A * (b * cross G p w + 2*ε*|b| * L) := by
  have g := h.mixed p w
  have i : (∫ x, inner (f x) p * inner (f x) w ∂μ) = ∫ x, inner (f x) p ∂μ := by
    apply integral_congr_ae
    filter_upwards [h.unity] with x hx
    simp only [hx,mul_one]
  rw [i] at g
  have hn := h.area
  have he := h.error
  have hv := l1_nonneg p
  have hw := l1_nonneg w
  have hh := h.size
  have h₀ := hv.trans hp
  have t : |b| * (A*ε*l1 p*l1 w) ≤ |b| * (A*ε*L*2) := by gcongr
  have m := mul_le_mul_of_nonneg_left g (abs_nonneg b)
  rw [← abs_mul] at m
  linarith only [(le_abs_self _).trans m,t]

theorem constant :
    μ.real Set.univ ≤ A * (cross G w w + 4*ε) := by
  have g := h.square h.size
  have i : (∫ x, inner (f x) w ^ 2 ∂μ) = μ.real Set.univ := by
    have u : ∀ᵐ x ∂μ, inner (f x) w ^ 2 = (1:ℝ) := by
      filter_upwards [h.unity] with x hx
      simp [hx]
    rw [integral_congr_ae u,integral_const,smul_eq_mul,mul_one]
  linarith only [g,i]

end Local

end Moment
end
end N18.Interpolation.Shells
