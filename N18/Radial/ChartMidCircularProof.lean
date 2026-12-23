import N18.Radial.ChartMidClamp

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle Real

theorem val_eq (a : ℤ) : (val a : ℝ) = real a := by
  unfold val real
  push_cast
  rfl

theorem tolerance_le : (tolerance:ℝ) ≤ tick := by
  norm_num [tolerance,tick,unit]

theorem circular_ok {a : ℤ} {x k : ℝ} (h : Near a x k)
    (hx : x ∈ Set.Icc (0:ℝ) π) (hk : k ≤ 1000000) :
    Near (circular a).cos (cos x) (k+2) ∧ Near (circular a).sin (sin x) (k+2) := by
  have q := taylor_sum a 40
  have r := taylor_pos a 40
  have t : |val a| ≤ 4 := by
    have z := h.mono hk
    have u : |x| ≤ 7/2 := by
      rw [abs_of_nonneg hx.1]
      linarith only [hx.2,pi_lt_d2]
    have g : |(val a:ℝ)| ≤ 4 := by
      rw [val_eq]
      exact z.bound u (by norm_num [tick,unit])
    exact_mod_cast g
  have p := rational_round q.1 r
  have s := rational_round q.2 r
  have e := cos_ok t
  have f := sin_ok t
  rw [val_eq,abs_sub_comm] at e f
  have h₁ := (abs_cos_sub_cos_le (real a) x).trans h
  have h₂ := (abs_sin_sub_sin_le (real a) x).trans h
  have a₁ := p.link (show |((approx (val a)).1:ℝ)-cos (real a)| ≤ 1*tick from
    (e.trans tolerance_le).trans_eq (one_mul _).symm)
  have a₂ := s.link (show |((approx (val a)).2:ℝ)-sin (real a)| ≤ 1*tick from
    (f.trans tolerance_le).trans_eq (one_mul _).symm)
  rw [show k+2 = 1+1+k by ring]
  exact ⟨(a₁.link h₁).clamp (abs_cos_le_one _),(a₂.link h₂).clamp (abs_sin_le_one _)⟩

end
end N18.Radial.MidCalc
