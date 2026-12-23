import N18.Radial.ChartTinyFocusSigned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Quick TinyNative.Delta.Shifted
open TinyNative.Delta.Shifted.Meter Arch.Fleet
set_option maxRecDepth 3000
set_option maxHeartbeats 140000

namespace Details

theorem rat_sub (x y : ℤ) : rat (x-y) = rat x - rat y := by simp [rat,sub_div]

theorem rat_zero : rat 0 = 0 := by simp [rat]

theorem rat_mul_div (p : ℤ) {s : ℤ} (hs : 0 < s) :
    rat p / rat s ≤ rat (upDiv (p*radix) s) := by
  have t : 0 < (s:ℚ) := by exact_mod_cast hs
  rw [rat,rat,rat,← show radix = Fast.Word.unit by rfl,div_div_div_cancel_right₀ radix_q.ne']
  rw [div_le_div_iff₀ t radix_q]
  exact_mod_cast upDiv_ge (p*radix) hs

theorem extent_zero (c : Charge) (u : ℚ) (hu : 0 ≤ u) (p : ℤ) :
    0 ≤ rat (extent (fee c u) p) := by
  unfold extent
  split
  · rw [rat_zero]
  split
  next h =>
    have ht : Monotone rat := fun _ _ h => rat_mono h
    rw [ht.map_min]
    refine le_min (hu.trans (le_up u)) ((div_nonneg ?_ ?_).trans (rat_mul_div _ h))
    · exact rat_zero.ge.trans (rat_mono (le_max_left 0 p))
    exact rat_zero.ge.trans (rat_mono h.le)
  exact hu.trans (le_up u)

theorem extent_le (c : Charge) {u q : ℚ} {p : ℤ} (hu : 0 ≤ u) (hp : q ≤ rat p) :
    c.upper u q ≤ rat (extent (fee c u) p) := by
  unfold Charge.upper
  split
  · exact extent_zero c u hu p
  next h =>
    have hn : ¬p < (fee c u).rent := by
      have hr : rat (fee c u).rent ≤ rat p := (down_le c.floor).trans ((le_of_not_gt h).trans hp)
      intro e
      exact (not_lt_of_ge hr) (div_lt_div_of_pos_right (Int.cast_lt.mpr e) radix_q)
    rw [extent,if_neg hn]
    by_cases hs : 0 < (fee c u).slope
    · rw [if_pos hs]
      have h₁ : 0 < rat (fee c u).slope := div_pos (by exact_mod_cast hs) radix_q
      have h₂ : rat (fee c u).slope ≤ c.slope := down_le c.slope
      have ht : Monotone rat := fun _ _ h => rat_mono h
      rw [if_pos (h₁.trans_le h₂),ht.map_min]
      refine min_le_min (le_up u) (le_trans ?_ (rat_mul_div _ hs))
      have ha : rat p ≤ rat (max 0 p) := rat_mono (le_max_right ..)
      have hz : 0 ≤ rat (max 0 p) := by rw [← rat_zero]; exact rat_mono (le_max_left ..)
      exact (div_le_div_iff₀ (h₁.trans_le h₂) h₁).mpr
        (mul_le_mul (hp.trans ha) h₂ h₁.le hz)
    rw [if_neg hs]
    split
    · exact (min_le_left ..).trans (le_up u)
    exact le_up _

theorem width_le (c : Charge) {u q : ℚ} {p : ℤ} (hu : 0 ≤ u) (hp : q ≤ rat p) :
    c.mass u q ≤ rat (width (fee c u) p) := by
  have ht : Monotone rat := fun _ _ h => rat_mono h
  rw [Charge.mass,width,ht.map_max,rat_zero,rat_sub]
  exact max_le_max le_rfl (sub_le_sub (extent_le c hu hp) (down_le c.start))

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
