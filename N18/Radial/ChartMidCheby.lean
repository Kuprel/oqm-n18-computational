import N18.Radial.ChartMidPropagate

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open Real

theorem wave_step (a : ℤ) (n : ℕ) :
    wave a (n+2) = 2 * product a (wave a (n+1)) - wave a n := by
  simp only [wave,recurrence]

theorem cos_step (x : ℝ) (n : ℕ) :
    cos (((n+2:ℕ):ℝ)*x) = 2*cos x * cos (((n+1:ℕ):ℝ)*x) - cos (n*x) := by
  rw [mul_right_comm (2:ℝ),two_mul_cos_mul_cos]
  push_cast
  rw [show ((n:ℝ)+1)*x-x=n*x by ring,show ((n:ℝ)+1)*x+x=(n+2)*x by ring]
  ring

theorem wave_error {a : ℤ} {x k : ℝ} (h : Near a (cos x) k) (ha : |real a| ≤ 1)
    (n : ℕ) : Near (wave a n) (cos (n*x)) ((n:ℝ)^2*(1+k)) := by
  let d := fun m : ℕ => real (wave a m) - cos (m*x)
  unfold Near
  rw [mul_assoc]
  have hp := tick_pos
  have hk := h.pos
  apply propagate (d:=d) ha (by positivity)
  · simp [d,wave,recurrence]
  · simpa [d,wave,recurrence,Near] using h.mono (show k ≤ 1+k by linarith)
  · intro m
    have e : d (m+2) - (2*real a*d (m+1)-d m) =
        2*(real (product a (wave a (m+1))) - real a * real (wave a (m+1))) +
        2*(real a - cos x) * cos (((m+1:ℕ):ℝ)*x) := by
      unfold d
      rw [cos_step,wave_step,real_sub,real_mul]
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (product_real _ _) (by norm_num))
      ((mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
        (mul_le_mul_of_nonneg_left h (by norm_num)))).trans_eq (by ring)

end
end N18.Radial.MidCalc
