import N18.Radial.SchurFiber

namespace N18.Interpolation.Schur
noncomputable section

/-- The price paid after removing the contribution of the zero-demand
partners, in coordinates scaled by the imbalance. -/
def net (a R z y : ℝ) := (2*a-R)*z + a*max 0 (y-z)

theorem net_flat {a : ℝ} (ha : 0 ≤ a) (R z y : ℝ) :
    (2*a-R)*z ≤ net a R z y :=
  le_add_of_nonneg_right (mul_nonneg ha (le_max_left _ _))

theorem net_ramp {a : ℝ} (ha : 0 ≤ a) (R z y : ℝ) :
    a*y + (a-R)*z ≤ net a R z y := by
  unfold net
  linarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (y-z)) ha]

theorem net_eq (a R z y : ℝ) :
    net a R z y = a*max (2*z) (y+z) - R*z := by
  unfold net
  rcases le_total y z with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (by linarith only [h] : y+z ≤ 2*z)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (by linarith only [h] : 2*z ≤ y+z)]
    ring

/-- Replace the height at the given point by the height at the start
of its radial section. The replacement is valid on either side of the kink. -/
theorem net_height {a A R z t y e : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hR' : R ≤ 2*a)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (he : 0 ≤ e)
    (drift : |t-z| ≤ e*y) (discount : 2*a*e ≤ A-a) :
    net a R t y ≤ net A R z y := by
  have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) he
  have step : net a R z y + 2*a*(e*y) ≤ net A R z y := by
    rw [net_eq a, net_eq A]
    have lower : y ≤ max (2*z) (y+z) :=
      (le_add_of_nonneg_right hz).trans (le_max_right _ _)
    linarith only [mul_le_mul discount lower hy (h.trans discount)]
  apply le_trans _ step
  have d := abs_le.mp drift
  rcases le_total y t with hyt|hyt
  · have hb := mul_le_mul_of_nonneg_left d.2 (sub_nonneg.mpr hR')
    have hn := mul_nonneg hR (mul_nonneg he hy)
    rw [net,max_eq_left (sub_nonpos.mpr hyt)]
    linarith only [hb,hn,net_flat ha R z y]
  · rw [net,max_eq_right (sub_nonneg.mpr hyt)]
    rcases le_total a R with hr|hr
    · have h₅ := mul_le_mul_of_nonneg_left d.1 (sub_nonneg.mpr hr)
      have h₆ := mul_le_mul_of_nonneg_right hR' (mul_nonneg he hy)
      linarith only [h₅, h₆, mul_nonneg ha (mul_nonneg he hy), net_ramp ha R z y]
    · have h₅ := mul_le_mul_of_nonneg_left d.2 (sub_nonneg.mpr hr)
      linarith only [h₅, mul_nonneg hR (mul_nonneg he hy), mul_nonneg ha (mul_nonneg he hy),
        net_ramp ha R z y]

theorem net_scaled {a A R z t y c : ℝ} (ha : 0 ≤ a)
    (hR : 0 ≤ R) (hR' : R ≤ 2*a) (hz : 0 ≤ z) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (drift : |t-z| ≤ 2*c*y) (discount : a ≤ A*(1-4*c)) (hA : 0 ≤ A) :
    (2*a-R)*t + a*max 0 (y-t) ≤ A*max (2*z) (y+z) - R*z := by
  rw [← net_eq]
  apply net_height ha hR hR' hz hy (by positivity) drift
  have h : a ≤ A := by linarith only [discount, mul_nonneg hA hc]
  linarith only [discount, mul_le_mul_of_nonneg_right h hc]

/-- If the residual charge can be paid, the flat price permits a lower
bound on price and an upper bound on height simultaneously. -/
theorem north_cap {a R z y p d u : ℝ} (ha : 0 < a) (hr : R < 2*a)
    (hd : d ≤ z) (hu : z ≤ u) (hp : net a R z y ≤ p) :
    (2*a-R)*d ≤ p ∧
    (R ≤ a → y ≤ (p+R*d)/a-d) ∧
    (a ≤ R → y ≤ (p+(R-a)*min u (p/(2*a-R)))/a) := by
  have h := (net_flat ha.le R z y).trans hp
  have hl := (net_ramp ha.le R z y).trans hp
  have h' := sub_pos.mpr hr
  refine ⟨(mul_le_mul_of_nonneg_left hd h'.le).trans h, ?_, ?_⟩
  · intro e
    rw [le_sub_iff_add_le, le_div_iff₀ ha]
    linarith only [hl, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr e)]
  · intro e
    have htop : z ≤ min u (p/(2*a-R)) :=
      le_min hu ((le_div_iff₀ h').mpr (by linarith only [h]))
    rw [le_div_iff₀ ha]
    linarith only [hl,mul_le_mul_of_nonneg_left htop (sub_nonneg.mpr e)]

theorem other_cap {b d u p : ℝ} (hb : 0 < b)
    (hp : b*max (2*d) u ≤ p) :
    2*b*d ≤ p ∧ u-d ≤ p/b-d := by
  have h := (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact hp : max (2*d) u * b ≤ p)
  have h' := (le_div_iff₀ hb).mp ((le_max_left _ _).trans h)
  exact ⟨by linarith only [h'], sub_le_sub_right ((le_max_right _ _).trans h) _⟩

theorem other_eq (b d u : ℝ) :
    2*b*d + b*max 0 (u-d-d) = b*max (2*d) u := by
  rcases le_total u (2*d) with h|h
  · rw [max_eq_left (by linarith only [h] : u-d-d ≤ 0), max_eq_left h]
    ring
  · rw [max_eq_right (by linarith only [h] : 0 ≤ u-d-d), max_eq_right h]
    ring

end
end N18.Interpolation.Schur
