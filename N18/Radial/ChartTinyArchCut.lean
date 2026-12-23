import N18.Radial.ChartTinyArchUsage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem rat_zero : rat 0 = 0 := by simp [rat]
theorem rat_strict : StrictMono rat :=
  fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) radix_q

theorem cut_le (l u a : ℤ) {f : ℤ} (h : 0 ≤ f) : cutAt l u f a ≤ f := by
  unfold cutAt
  split
  · exact h
  split
  · exact le_rfl
  exact min_le_left ..

theorem cut_ok {l u a f : ℤ} {y : ℝ}
    (hy : y ∈ Ioc 0 (rat f:ℝ)) (he : l ≤ a)
    (h : line (rat l) (rat u) y ≤ rat a) : y ≤ rat (cutAt l u f a) := by
  rw [cutAt,if_neg (not_lt.mpr he)]
  split
  · exact hy.2
  next ha =>
    rw [rat_strict.monotone.map_min,Rat.cast_min]
    refine le_min hy.2 ?_
    have hd : 0 < u-l := sub_pos.mpr (lt_of_le_of_lt he (lt_of_not_ge ha))
    have hh : ((a:ℝ)-l)*radix ≤ (upDiv ((a-l)*radix) (u-l):ℝ)*((u:ℝ)-l) := by
      exact_mod_cast upDiv_ge ((a-l)*radix) hd
    rw [line,rat_cast,rat_cast,rat_cast] at h
    rw [rat_cast,le_div_iff₀ radix_r]
    have h' : y*((u:ℝ)-l) ≤ (a:ℝ)-l := by
      have m := radix_r
      field_simp at h
      linarith only [h]
    have t : 0 < (u:ℝ)-l := by exact_mod_cast hd
    rw [← mul_le_mul_iff_of_pos_right t,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h' radix_r.le).trans hh

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
