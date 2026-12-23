import N18.Radial.ChartMidTrackProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle Real

theorem rounded (x : ℚ) : Near (N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle.round x) x 1 := by
  have e := rounding x
  change (N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle.round x : ℝ) ≤ (x : ℝ) * unit ∧ (x : ℝ) * unit ≤ (N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle.round x : ℝ)+1 at e
  have h := unit_cast
  rw [Near,real,tick,abs_le]
  constructor <;> field_simp <;> linarith only [e.1,e.2]

theorem near_capture {a b : ℤ} {x : ℝ} (h : captures a b x) : Near a x b := by
  rw [Near,abs_sub_comm,← val_eq,tick,← mul_div_assoc,mul_one]
  exact h.dist

theorem wave_bound {x : ℤ} {t k : ℝ} (h : Near x (cos t) k)
    (hx : |real x| ≤ 1) (hk : k ≤ 1000000) {n : ℕ} (hn : n ≤ 81) :
    |real (wave x n)| ≤ 2 := by
  refine (wave_error h hx n).bound (abs_cos_le_one _) ?_
  have h₁ : (n:ℝ)^2 ≤ 81^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  have h₂ := mul_le_mul h₁ (show 1+k ≤ 1000001 by linarith)
    (by have := h.pos; positivity) (by positivity)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ tick_pos.le)).trans
    (by norm_num [tick,unit])

end
end N18.Radial.MidCalc
