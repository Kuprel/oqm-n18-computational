import N18.Radial.ChartMidThreshold

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Envelope

theorem factor_nonnegative {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ Envelope.factor d x := by
  unfold Envelope.factor
  split
  · exact le_rfl
  · next h =>
    have := lt_of_not_ge h
    split <;> positivity

theorem factor_increases {d : ℝ} (hd : 0 < d) : Monotone (Envelope.factor d) := by
  intro x y h
  by_cases a : x ≤ 0
  · rw [show Envelope.factor d x = 0 by exact if_pos a]
    exact factor_nonnegative hd y
  have b := lt_of_not_ge a
  have c := b.trans_le h
  have tx : 0 < (x+d)^2 := by positivity
  have ty : 0 < (y+d)^2 := by positivity
  unfold Envelope.factor
  rw [if_neg a,if_neg c.not_ge]
  by_cases e : y ≤ d
  · rw [if_pos e,if_pos (h.trans e),(div_le_div_iff₀ tx ty)]
    have m := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr
      (show x*y ≤ d*d from mul_le_mul (h.trans e) e c.le hd.le))
    linarith only [m]
  rw [if_neg e]
  split
  · rw [div_le_div_iff₀ tx (by positivity : (0:ℝ) < 4*d)]
    linarith only [sq_nonneg (x-d)]
  · exact le_rfl

namespace Limit

def weight (a d m : ℤ) : ℤ :=
  if m ≤ 0 then 0 else
  if m ≤ d then Fixed.up (a*m*priceUnit*priceDen) (unit*(m+d)^2)
  else Fixed.up (a*priceUnit*priceDen) (unit*4*d)

theorem weight_ok {d : ℤ} (hd : 0 < d) (a m : ℤ) :
    real a * Envelope.factor (price d) (price m) ≤ rate (weight a d m) := by
  have u := unit_cast
  have r := price_pos
  have s := rate_pos
  have t : (0:ℝ) < d := by exact_mod_cast hd
  unfold weight Envelope.factor
  by_cases e : m ≤ 0
  · have q : price m ≤ 0 := (price_mono e).trans_eq price_zero
    rw [if_pos q,if_pos e]
    simp [rate]
  · have j : 0 < m := lt_of_not_ge e
    have p : (0:ℝ) < m := by exact_mod_cast j
    have q : 0 < price m := div_pos p r
    rw [if_neg q.not_ge,if_neg e]
    split
    · next b =>
      have z : m ≤ d := by
        unfold price at b
        exact_mod_cast (div_le_div_iff_of_pos_right r).mp b
      rw [if_pos z]
      have v := Fixed.le_up (a*m*priceUnit*priceDen)
        (show 0 < unit*(m+d)^2 by have := unit_pos; positivity)
      push_cast at v
      unfold price real rate
      rw [← add_div]
      field_simp
      linarith only [v]
    · next b =>
      rw [if_neg (mt (fun q => price_mono q) b)]
      have v := Fixed.le_up (a*priceUnit*priceDen)
        (show 0 < unit*4*d by have := unit_pos; positivity)
      push_cast at v
      unfold price real rate
      field_simp
      linarith only [v]

end Limit

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
