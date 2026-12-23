import N18.Radial.ChartTinyArchGramBound
import N18.Radial.ChartTinyDeltaLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

/-- The maximum of (b*t-a)/t² occurs at an endpoint or at 2*a/b. -/
theorem left_bound {a b l t r : ℝ} (hl : 0 < l) (ht : l ≤ t)
    (ha : 2*a ≤ b*l) (hn : 0 ≤ a) (h : b*l-a ≤ r*l^2) : b*t-a ≤ r*t^2 := by
  have u := mul_le_mul_of_nonneg_left ht (show 0 ≤ b*l-a by linarith only [ha,hn])
  have v := mul_le_mul_of_nonneg_right ha hl.le
  have w : 0 ≤ (b*l-a)*t-a*l := by linarith only [u,v]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  linarith only [mul_nonneg (sub_nonneg.mpr ht) w,mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem right_bound {a b l t r : ℝ} (hl : 0 < l) (ht : t ≤ l) (ht' : 0 ≤ t)
    (ha : b*l ≤ 2*a) (hn : 0 ≤ a) (h : b*l-a ≤ r*l^2) : b*t-a ≤ r*t^2 := by
  have u := mul_le_mul_of_nonneg_left ht hn
  have v := mul_le_mul_of_nonneg_right ha ht'
  have w : 0 ≤ a*l-(b*l-a)*t := by linarith only [u,v]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  linarith only [mul_nonneg (sub_nonneg.mpr ht) w,mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem vertex_bound {a b t r : ℝ} (ha : 0 < a) (h : b^2 ≤ r*(4*a)) :
    b*t-a ≤ r*t^2 := by
  apply le_of_mul_le_mul_right _ ha
  linarith only [sq_nonneg (b*t-2*a),mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem within {l h a b r : ℤ} {t : ℝ}
    (h₀ : 0 ≤ Rank.bound l h a b) (h₁ : Rank.bound l h a b ≤ r)
    (ht : 0 ≤ t) (hl : (l:ℝ) ≤ t) (hh : 0 < h → t ≤ (h:ℝ)) :
    (b:ℝ)*t - a ≤ ((r:ℝ)*TinyNative.Delta.scale^2)*t^2 := by
  unfold Rank.bound at h₀ h₁
  split at h₀
  · omega
  rename_i ha
  rw [if_neg ha] at h₁
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast le_of_not_gt ha
  split at h₀
  · next hb =>
    rw [if_pos hb] at h₁
    have hw : (0:ℝ) ≤ r := by exact_mod_cast h₁
    have hu : (b:ℝ) ≤ 0 := by exact_mod_cast hb
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hu ht).trans ha')).trans
      (by positivity)
  rename_i hb
  rw [if_neg hb] at h₁
  split at h₀
  · next v =>
    rw [if_pos v] at h₁
    simp only [Bool.and_eq_true,decide_eq_true_eq] at v
    refine left_bound (by exact_mod_cast v.1) hl (by exact_mod_cast v.2) ha' ?_
    rw [mul_assoc]
    exact_mod_cast le_trans (le_max_right ..) (paid_jump h₀ h₁)
  rename_i vl
  rw [if_neg vl] at h₁
  split at h₀
  · next v =>
    rw [if_pos v] at h₁
    simp only [Bool.and_eq_true,decide_eq_true_eq] at v
    refine right_bound (by exact_mod_cast v.1) (hh v.1) ht (by exact_mod_cast v.2) ha' ?_
    rw [mul_assoc]
    exact_mod_cast le_trans (le_max_right ..) (paid_jump h₀ h₁)
  rename_i vh
  rw [if_neg vh] at h₁
  split at h₀
  · next va =>
    rw [if_pos va] at h₁
    refine vertex_bound (by exact_mod_cast va) ?_
    rw [mul_assoc,mul_comm ((TinyNative.Delta.scale:ℝ)^2)]
    exact_mod_cast paid_jump h₀ h₁
  omega

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
