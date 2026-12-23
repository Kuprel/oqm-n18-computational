import N18.Majority.Wings
import N18.Majority.Star
import N18.Majority.Ribbon
import N18.Majority.Compass
import N18.Harmonic.Centered

/-! # Exact angular coordinates and their bounds -/
noncomputable section
namespace N18.Majority.Compass
open Real Five Quadrature
open Fence (dil)
open Harmonic (U u_pos)
open Harmonic.Angle (B cosine b_pos cosine_gap)

def node (m j : ℕ) := (2*(j:ℝ)+1)*step m
def X (a θ : ℝ) := cos θ/(r₁ a*dil)
def Y (a θ : ℝ) := cos (2*θ)/(r₂ a*dil)

variable {m : ℕ}

theorem short (hm : 500 ≤ m) : 0 < step m ∧ step m ≤ 1/600 := by
  have h₁ : (500:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : 0 < (m:ℝ) := by linarith
  refine ⟨(step_bounds (by omega : 0 < m)).1,?_⟩
  unfold step
  rw [div_le_iff₀ (by positivity)]
  linarith only [pi_lt_d2,h₁]

theorem range_good (hm : 500 ≤ m) : good (step m) := by
  have ⟨h,h'⟩ := short hm
  exact ⟨h,by linarith only [pi_gt_three,h']⟩

theorem factor_low (hm : 500 ≤ m) : 99999/100000 ≤ cos (2*step m) := by
  have ⟨h,h'⟩ := short hm
  have e := (show |sin (step m)| ≤ |step m| from abs_sin_le_abs).trans (by rwa [abs_of_pos h] : |step m| ≤ 1/600)
  have d := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at d
  rw [cos_two_mul_eq_one_sub]
  linarith only [d]

theorem r₁_le (hm : 500 ≤ m) : r₁ (step m) ≤ 1 := by
  have hp := ca_pos (range_good hm)
  rw [r₁,div_le_iff₀ (by positivity),cos_two_mul]
  linarith only [mul_nonneg (sub_nonneg.mpr (cos_le_one (step m)))
    (show 0 ≤ 4*cos (step m)+1 by positivity)]

theorem factor_bounds (hm : 500 ≤ m) :
    (1 ≤ r₁ (step m)*dil ∧ 1 ≤ r₂ (step m)*dil) ∧
    1/r₁ (step m) ≤ 1 + 1/100000 := by
  have hp := ca_pos (range_good hm)
  have hs := cos_le_one (step m)
  have hr := factor_low hm
  have h : (299998:ℝ)/300000 ≤ r₁ (step m) := by
    rw [r₁,le_div_iff₀ (by positivity)]
    linarith only [hr,hs]
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold dil
    linarith only [h]
  · have e := mul_le_mul (show (299998:ℝ)/100000 ≤ 2*cos (2*step m)+1 by linarith only [hr])
      hr (by norm_num) (by linarith only [hr])
    unfold r₂ dil
    linarith only [e]
  · rw [div_le_iff₀ (r₁_pos (range_good hm))]
    linarith only [h]

theorem X_le (hm : 500 ≤ m) (θ : ℝ) : |X (step m) θ| ≤ 1 := by
  have h := (factor_bounds hm).1.1
  have hp := zero_lt_one.trans_le h
  rw [X,abs_div,abs_of_pos hp,div_le_one hp]
  exact (abs_cos_le_one _).trans h

theorem Y_le (hm : 500 ≤ m) (θ : ℝ) : |Y (step m) θ| ≤ 1 := by
  have h := (factor_bounds hm).1.2
  have hp := zero_lt_one.trans_le h
  rw [Y,abs_div,abs_of_pos hp,div_le_one hp]
  exact (abs_cos_le_one _).trans h

theorem normalized (hm : 500 ≤ m) (θ : ℝ) :
    |dil*X (step m) θ - cos θ| ≤ 1/100000 := by
  have h := (factor_bounds hm).2
  have hp := r₁_pos (range_good hm)
  have hq : 0 < dil := by norm_num [dil]
  have hl := (one_le_div hp).mpr (r₁_le hm)
  rw [show dil*X (step m) θ - cos θ = (1/r₁ (step m)-1)*cos θ by unfold X;field_simp,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hl) (abs_cos_le_one _)).trans (by linarith only [h])

theorem sum_over (f : Fin 5 → ℝ) (a : ℝ) :
    (∑ i, f i)/a = ∑ i, f i / a := by simp only [div_eq_mul_inv,Finset.sum_mul]

theorem weighted_X (hm : 500 ≤ m) (y z : ℝ) :
    ∑ j, weight (step m) y j * X (step m) (z+pos (step m) j) = cos (z+y)/dil := by
  simp only [X,← mul_div_assoc,← sum_over,(rotated (range_good hm) y z).1]
  exact mul_div_mul_left _ _ (r₁_pos (range_good hm)).ne'

theorem weighted_Y (hm : 500 ≤ m) (y z : ℝ) :
    ∑ j, weight (step m) y j * Y (step m) (z+pos (step m) j) = cos (2*(z+y))/dil := by
  simp only [Y,← mul_div_assoc,← sum_over,(rotated (range_good hm) y z).2]
  exact mul_div_mul_left _ _ (r₂_pos (range_good hm)).ne'

#print axioms weighted_Y
end N18.Majority.Compass
