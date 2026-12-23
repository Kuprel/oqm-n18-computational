import N18.Radial.ChartMidNear

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


/-- Squared seminorm preserved by the exact two-term Chebyshev recurrence. -/
def Energy (x d e k : ℝ) := d^2 + e^2 - 2*x*d*e ≤ k^2

namespace Energy

variable {x d e k u m : ℝ}

theorem point (h : Energy x d e k) (hx : |x| ≤ 1) (hk : 0 ≤ k) :
    |e-x*d| ≤ k := by
  have h₁ : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [← sq_le_sq₀ (abs_nonneg _) hk,sq_abs]
  unfold Energy at h
  linarith only [h,mul_le_mul_of_nonneg_right h₁ (sq_nonneg d)]

theorem next (h : Energy x d e k) (hx : |x| ≤ 1) (hk : 0 ≤ k) :
    |e| ≤ |d|+k := by
  have a := h.point hx hk
  calc
    _ = |x*d+(e-x*d)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx) a)

theorem advance (h : Energy x d e k) (hx : |x| ≤ 1) (hk : 0 ≤ k)
    (hu : |u| ≤ m) : Energy x e (2*x*e-d+u) (k+m) := by
  have h₁ : Energy x e d k := by unfold Energy at *; linarith only [h]
  have v := h₁.point hx hk
  have a : (x*e-d)*u ≤ k*m := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul v hu (abs_nonneg _) hk
  have b : u^2 ≤ m^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  unfold Energy at h ⊢
  linarith only [h,a,b]

end Energy

end
end N18.Radial.MidCalc
