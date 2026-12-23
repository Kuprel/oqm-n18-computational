import N18.Radial.SchurRegions

namespace N18.Interpolation.Schur
noncomputable section

/-- A lower price that uses both endpoints of the allowed height range.
The two positive-part terms place the breakpoints at the two endpoints. -/
def profile (e h b k d u y : ℝ) : ℝ :=
  e*y + h*d + k*max 0 (y-d) + (b-k)*max 0 (y-u)

/-- Twice the cumulative price of the initial interval. -/
def profileCost (e h b k d u x : ℝ) : ℝ :=
  e*x^2 + twiceCost k h d x + (b-k)*(max 0 (x-u))^2

theorem lower_profile {a b R k d z u y : ℝ} (hd : d ≤ z) (hu : z ≤ u)
    (hk : 0 ≤ k) (hh : k ≤ a+b-R) (hb : k ≤ b) :
    profile (a-b) (a+b-R) b k d u y ≤
      a*(y+z) + b*max 0 (z-y) - R*z := by
  have h₁ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hh)
  have h₂ := mul_le_mul_of_nonneg_left
    (max_le_max_left 0 (sub_le_sub_left hu y)) (sub_nonneg.mpr hb)
  have h₃ : d + max 0 (y-d) ≤ z + max 0 (y-z) := by
    rcases le_total y d with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),add_zero]
      exact hd.trans (le_add_of_nonneg_right (le_max_left _ _))
    · rw [max_eq_right (sub_nonneg.mpr h)]
      linarith only [le_max_right (0:ℝ) (y-z)]
  have h₄ : max 0 (z-y) = z-y + max 0 (y-z) := by
    rcases le_total y z with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
      ring
  unfold profile
  rw [h₄]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hk]

/-- Below the flat price no point is retained. Otherwise the residual
width is bounded by these two linear inequalities. -/
theorem profile_width {a b R d z u y p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hh : 0 < a+b-R) (hd : d ≤ z) (hu : z ≤ u) (hy : 0 ≤ y)
    (hp : a*(y+z) + b*max 0 (z-y) - R*z ≤ p) :
    (a+b-R)*d ≤ p ∧
    (R ≤ a → y ≤ (p+R*d)/a-d) ∧
    (a ≤ R → y ≤ (p+(R-a)*min u (p/(2*a-R)))/a) := by
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (z-y)) hb
  have h' := mul_le_mul_of_nonneg_left (le_max_left 0 (z-y)) hb
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,h,mul_le_mul_of_nonneg_left hd hh.le,
      mul_nonneg (sub_nonneg.mpr hba) hy]
  · intro e
    rw [le_sub_iff_add_le,le_div_iff₀ ha]
    linarith only [hp,h',mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr e)]
  · intro e
    have hpos : 0 < 2*a-R := by linarith only [hba,hh]
    have c : (2*a-R)*y ≤ p := by
      rcases le_total y z with h₀|h₀
      · linarith only [hp,h,mul_le_mul_of_nonneg_left h₀ hh.le]
      · linarith only [hp,h',mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr e)]
    rw [le_div_iff₀ ha]
    rcases le_total u (p/(2*a-R)) with l|l
    · rw [min_eq_left l]
      linarith only [hp,h',mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr e)]
    · rw [min_eq_right l]
      have yl := (le_div_iff₀ hpos).mpr (show y*(2*a-R) ≤ p by linarith only [c])
      linarith only [c, mul_le_mul_of_nonneg_left yl (sub_nonneg.mpr e)]

open MeasureTheory Set

/-- On any selected measure with a bounded cumulative distribution, the
least possible profile cost is the cost of the initial interval. -/
theorem profile_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {y f : X → ℝ} {w n e h b k d u : ℝ}
    (hy : Integrable y μ) (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] y)
    (hn : 0 ≤ n) (he : 0 ≤ e) (hk : 0 ≤ k) (hb : k ≤ b) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hm : μ.real univ = w*n)
    (limit : ∀ t : ℝ, 0 ≤ t → μ.real {i | y i < t} ≤ w*t)
    (price : ∀ᵐ i ∂μ, profile e h b k d u (y i) ≤ f i) :
    w*profileCost e h b k d u n ≤ 2*∫ i, f i ∂μ := by
  have low := fiber_moment hy (le_refl (0:ℝ)) hm limit
  have eq : (∫ i, max 0 (y i-0) ∂μ) = ∫ i, y i ∂μ := by
    apply integral_congr_ae
    filter_upwards [h0] with i hi
    change 0 ≤ y i at hi
    rw [sub_zero,max_eq_right hi]
  rw [eq,sub_zero,max_eq_right hn] at low
  have ih (z : ℝ) : Integrable (fun i => max 0 (y i-z)) μ :=
    (integrable_const (0:ℝ)).sup (hy.sub (integrable_const z))
  have i₀ : Integrable (fun i => e*y i + h*d) μ :=
    (hy.const_mul _).add (integrable_const _)
  have i₁ : Integrable (fun i => e*y i + h*d + k*max 0 (y i-d)) μ :=
    i₀.add ((ih d).const_mul _)
  have p := integral_mono_ae (i₁.add ((ih u).const_mul (b-k))) hf price
  simp only [Pi.add_apply] at p
  rw [integral_add i₁ ((ih u).const_mul _), integral_add i₀ ((ih d).const_mul _),
    integral_add (hy.const_mul e) (integrable_const (h*d)),
    integral_const,hm,smul_eq_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at p
  unfold profileCost twiceCost
  linarith only [p,mul_le_mul_of_nonneg_left low he,
    mul_le_mul_of_nonneg_left (fiber_moment hy hd hm limit) hk,
    mul_le_mul_of_nonneg_left (fiber_moment hy hu hm limit) (sub_nonneg.mpr hb)]

theorem profile_flat {e h b k d u x p : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hb : k ≤ b) (hd : 0 ≤ d) (hx : 0 ≤ x) (hp : x ≤ p) (hp' : 0 < p) :
    (e+2*h*d/p)*x^2 ≤ profileCost e h b k d u x := by
  unfold profileCost
  linarith only [north_plateau hk hh hd (le_refl d) hx hp hp',
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (max 0 (x-u)))]

theorem profile_light {e h b d u x t : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (ht : t ≤ 1) (hd : t*x ≤ d) (hh : b*(1-t) ≤ h) :
    (e+2*h*t+b*(1-t)^2)*x^2 ≤ profileCost e h b b d u x := by
  unfold profileCost
  linarith only [north_boundary hb hx ht hd hh]

theorem profile_heavy {e h b d u x t : ℝ} (hh : 0 ≤ h) (hb : h ≤ b)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : t*x ≤ d) :
    (e+h+h*t^2)*x^2 ≤ profileCost e h b h d u x := by
  have h₁ := north_boundary hh hx ht' hd (show h*(1-t) ≤ h by
    linarith only [mul_nonneg hh ht])
  unfold profileCost
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (max 0 (x-u)))]

private theorem join_price {D M : ℝ} (h : 0 < D+M) (z x : ℝ) :
    (D*M/(D+M))*x^2 ≤ M*z^2+D*(x-z)^2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  linarith only [sq_nonneg (M*z-D*(x-z))]

/-- For a large debit, a second bound is obtained by using the upper
height as well. This can improve the estimate at large widths. -/
theorem profile_both {e h b d u x k M : ℝ} (hh : 0 ≤ h) (hb : h < b)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hk : 0 ≤ k) (hk' : k ≤ 1) (hd : k*u ≤ d)
    (hm : 0 ≤ M) (hm' : M ≤ h*k^2) :
    (e+h+(b-h)*M/(b-h+M))*x^2 ≤ profileCost e h b h d u x := by
  let z := min x u
  have hz : 0 ≤ z := le_min hx hu
  have h₁ := (mul_le_mul_of_nonneg_left (min_le_right x u) hk).trans hd
  have h₂ := (mul_le_of_le_one_left hz hk').trans (min_le_left x u)
  have h₃ : h*x^2 + M*z^2 ≤ twiceCost h h d x := by
    change k*z ≤ d at h₁
    change k*z ≤ x at h₂
    have aux : 2*(x-k*z)*(x-d)-(x-k*z)^2 ≤ (max 0 (x-d))^2 := by
      linarith only [sq_nonneg (max 0 (x-d)-(x-k*z)),
        mul_le_mul_of_nonneg_left (le_max_right 0 (x-d)) (sub_nonneg.mpr h₂)]
    have hs := mul_le_mul_of_nonneg_left aux hh
    unfold twiceCost
    linarith only [hs,mul_le_mul_of_nonneg_right hm' (sq_nonneg z),
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hh (mul_nonneg hk hz))]
  have hz' : max 0 (x-u) = x-z := by
    unfold z
    rcases le_total x u with h|h
    · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  unfold profileCost
  rw [hz']
  linarith only [h₃,join_price (add_pos_of_pos_of_nonneg (sub_pos.mpr hb) hm) z x]

end
end N18.Interpolation.Schur
