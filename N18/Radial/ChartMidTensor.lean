import N18.Radial.ChartMidMeanError

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
open Real

theorem mean_congr {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {m r C : ℝ} (hr : 0 < r) (h : ∀ x ∈ Icc (m-r) (m+r), |f x - g x| ≤ C) :
    |mean f m r - mean g m r| ≤ C := by
  have h₀ : m-r ≤ m+r := by linarith
  have e : ‖∫ x in m-r..m+r, f x - g x‖ ≤ C * |m+r-(m-r)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Real.norm_eq_abs]
    rw [Set.uIoc_of_le h₀] at hx
    exact h x ⟨hx.1.le,hx.2⟩
  rw [mean,mean,← sub_div,← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),abs_div,abs_of_pos (by positivity : 0 < 2*r)]
  rw [Real.norm_eq_abs,show m+r-(m-r) = 2*r by ring,
    abs_of_pos (by positivity : 0 < 2*r)] at e
  exact (div_le_iff₀ (by positivity : 0 < 2*r)).mpr e

variable {n N : ℕ} {J : Rule n} {f : ℝ → ℝ → ℝ} {M u v : ℝ} {H : ℚ}

def grid (J : Rule n) (f : ℝ → ℝ → ℝ) (a b u v : ℝ) :=
  J.approx (fun x => J.approx (f x) b v) a u

theorem tensor_error (hJ : J.Valid) (hu : 0 < u) (hv : 0 < v)
    (hx : (N:ℝ)*u ≤ H) (hy : (N:ℝ)*v ≤ H) (hH : H ≤ 6)
    (hc : Continuous f.uncurry) (hf : ∀ t, Spectrum N (f t))
    (hg : ∀ t, Spectrum N (fun x => f x t)) (hb : ∀ x y, |f x y| ≤ M) (a b : ℝ) :
    |mean (fun x => mean (f x) b v) a u - J.grid f a b u v| ≤
      2*((N+1:ℝ)*(2*M*(J.tolerance H:ℝ))) := by
  have e := approx_spectrum hg J b v
  have c : Continuous (fun x => mean (f x) b v) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _).div_const _
  have lo := mean_congr (m:=a) c e.cont hu (fun x _ => mean_error hJ hv hy hH (hf x) (hb x) b)
  have hi := mean_error hJ hu hx hH e (fun x => approx_bound hJ (hb x) b v) a
  rw [grid,two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add lo hi)

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
