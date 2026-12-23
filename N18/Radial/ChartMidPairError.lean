import N18.Radial.ChartMidPairSum
import N18.Radial.ChartMidWaveBound

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


variable {n : ℕ}

theorem sumI_eq (f : Fin n → ℤ) : sumI f = ∑ i, f i := by
  unfold sumI
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last,Fin.sum_univ_castSucc,ih (fun i => f i.castSucc)]

theorem sumI_real (f : Fin n → ℤ) : real (sumI f) = ∑ i, real (f i) := by
  rw [sumI_eq]
  simp only [real,Int.cast_sum,Finset.sum_div]

theorem sumI_near {f : Fin n → ℤ} {g k : Fin n → ℝ} (h : ∀ i, Near (f i) (g i) (k i)) :
    Near (sumI f) (∑ i, g i) (∑ i, k i) := by
  rw [Near,sumI_real,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

theorem half_near {k a b : ℝ} {x y : ℤ} {w : ℚ} (hw : 0 ≤ w)
    (ha : |a| ≤ 2500) (hb : |b| ≤ 2500) (hx : Near x a k) (hy : Near y b k)
    (hk : k ≤ 20000000) :
    Near (product (N18.Interpolation.LabelLaw.Ball.Chart.Fixed.Circle.round (w/2)) (x+y))
      ((w:ℝ)*((a+b)/2)) (5003+w*k) := by
  have e := hx.add hy
  have hl : |a+b| ≤ 5000 := (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by norm_num))
  have hi := e.bound hl (N:=5002) ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add hk hk) tick_pos.le)).trans (by norm_num [tick,unit]))
  have t := (rounded (w/2)).mul e (le_refl _) hi
  have hu : 0 ≤ (w:ℝ)/2 := by positivity
  rw [Rat.cast_div,Rat.cast_ofNat,abs_of_nonneg hu,div_mul_eq_mul_div,
    mul_div_assoc] at t
  exact t.mono (by linarith)

end
end N18.Radial.MidCalc
