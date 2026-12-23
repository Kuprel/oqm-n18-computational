import N18.Radial.ChartMidLocalBound
import N18.Radial.ChartMidEnvelope

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


namespace Envelope

def slope (flip : Bool) (A d a : ℝ) := A*prior flip + 2*dir flip*d*a

theorem scaled {A x d top a : ℝ} (flip : Bool) (hA : 0 < A) (hd : 0 < d)
    (ht : dir flip * x ≤ top) (ha : A*factor d top ≤ a) :
    A*max x 0 ≤ a*x^2 + slope flip A d a*x + a*d^2 := by
  have e := mul_le_mul_of_nonneg_left (majorant flip hd ht le_rfl) hA.le
  have t := mul_le_mul_of_nonneg_right ha (sq_nonneg (dir flip*x+d))
  cases flip <;> simp only [slope,dir,if_true,if_false,Bool.false_eq_true] at e t ⊢ <;>
    linarith only [e,t]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {A d top a : ℝ}

theorem integral_le (flip : Bool) (hA : 0 < A) (hd : 0 < d)
    (ht : ∀ᵐ x ∂μ, dir flip * X x ≤ top) (ha : A*factor d top ≤ a)
    (hi : Integrable X μ) (hs : Integrable (fun x => X x ^ 2) μ) :
    A * hinge μ X ≤ a*(∫ x, X x^2 ∂μ) + slope flip A d a*(∫ x, X x ∂μ) +
      a*d^2*μ.real Set.univ := by
  let b := slope flip A d a
  have e : (∫ x, A*max (X x) 0 ∂μ) ≤ ∫ x, a*X x^2+b*X x+a*d^2 ∂μ := by
    refine integral_mono_ae ((hi.sup (integrable_zero _ _ _)).const_mul A)
      (((hs.const_mul a).add (hi.const_mul b)).add (integrable_const _)) ?_
    filter_upwards [ht] with x hx
    exact scaled flip hA hd hx ha
  have hg : Integrable (fun x => a*X x^2+b*X x) μ := (hs.const_mul a).add (hi.const_mul b)
  rw [integral_const_mul,integral_add hg (integrable_const _),
    integral_add (hs.const_mul a) (hi.const_mul b),integral_const_mul,integral_const_mul,
    integral_const,smul_eq_mul,mul_comm (μ.real Set.univ)] at e
  exact e

end Envelope

end Moment
end
end N18.Interpolation.Shells
