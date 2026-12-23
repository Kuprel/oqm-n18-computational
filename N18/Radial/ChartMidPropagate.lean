import N18.Radial.ChartMidPropagation

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


theorem propagate {x δ : ℝ} {d : ℕ → ℝ} (hx : |x| ≤ 1) (hd : 0 ≤ δ)
    (base : d 0 = 0) (one : |d 1| ≤ δ)
    (step : ∀ n, |d (n+2) - (2*x*d (n+1) - d n)| ≤ 2*δ) (n : ℕ) :
    |d n| ≤ (n:ℝ)^2*δ := by
  suffices h : ∀ m : ℕ, |d m| ≤ (m:ℝ)^2*δ ∧
      Energy x (d m) (d (m+1)) ((2*m+1)*δ) from (h n).1
  intro m
  induction m with
  | zero =>
    have e := pow_le_pow_left₀ (abs_nonneg _) one 2
    simpa [Energy,base] using e
  | succ n ih =>
    have hm : 0 ≤ (2*(n:ℝ)+1)*δ := by positivity
    have ht := ih.2.advance hx hm (step n)
    rw [show 2*x*d (n+1)-d n + (d (n+2)-(2*x*d (n+1)-d n)) = d (n+2) by ring] at ht
    constructor
    · push_cast
      exact (ih.2.next hx hm).trans ((add_le_add ih.1 le_rfl).trans_eq (by ring))
    · rw [Nat.cast_succ,show (2*((n:ℝ)+1)+1)*δ = (2*n+1)*δ + 2*δ by ring]
      exact ht

end
end N18.Radial.MidCalc
