import N18.Majority.Five

/-! # Signs of the five trigonometric interpolation weights -/
noncomputable section
namespace N18.Majority.Five
open Real

variable {a y : ℝ}

theorem expect_product (p q y u w c d : ℝ) :
    expect p q y u w c d = (1-q)*cos (u-w)/2+c*d+q*cos (y+u)*cos (y+w)
      -d*p*cos (y+u)-c*p*cos (y+w) := by
  have h := Real.cos_add_cos (y+u+(y+w)) (y+u-(y+w))
  rw [show (y+u+(y+w)+(y+u-(y+w)))/2 = y+u by ring,
    show (y+u+(y+w)-(y+u-(y+w)))/2 = y+w by ring,
    show y+u+(y+w)=2*y+(u+w) by ring,show y+u-(y+w)=u-w by ring] at h
  unfold expect
  linear_combination q/2*h

theorem ca_pos (ha : good a) : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],by linarith [ha.1,ha.2]⟩
theorem ca2_pos (ha : good a) : 0 < cos (2*a) :=
  cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],by linarith [ha.1,ha.2]⟩

theorem r₁_pos (ha : good a) : 0 < r₁ a := by
  have := ca_pos ha
  have := ca2_pos ha
  unfold r₁
  positivity
theorem r₂_pos (ha : good a) : 0 < r₂ a := by
  have := ca2_pos ha
  unfold r₂
  positivity

theorem cos_mono (ha : good a) (hy : |y| ≤ a) : cos a ≤ cos y := by
  rw [← cos_abs y]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [ha.1,ha.2,pi_pos]) hy

theorem outer_pos (ha : good a) (y : ℝ) :
    0 ≤ expect (r₁ a) (r₂ a) y a a (cos a) (cos (3*a)) := by
  rw [expect_product,sub_self,cos_zero]
  refine le_trans (mul_nonneg (r₂_pos ha).le (sq_nonneg (1-cos (y+a)))) (le_of_eq ?_)
  have := ca_pos ha
  unfold r₁ r₂
  rw [cos_three_mul,cos_two_mul]
  field_simp
  ring

theorem c4 (a : ℝ) : cos (4*a) = 2*cos (2*a)^2-1 := by
  rw [show 4*a=2*(2*a) by ring,cos_two_mul]

theorem center_equality (ha : good a) (y : ℝ) :
    expect (r₁ a) (r₂ a) y 0 0 (cos (2*a)) (cos (4*a)) =
    (1-cos (2*a))^2*(6*cos (2*a)+5)/6 +
    r₁ a*(1-cos (2*a)^2)*(cos y-cos a) +
    r₂ a*(cos y-cos a)^2 := by
  rw [expect_product,sub_zero,cos_zero,add_zero,c4]
  have := ca_pos ha
  unfold r₁ r₂
  rw [cos_two_mul]
  field_simp
  ring

theorem center_pos (ha : good a) (hy : |y| ≤ a) :
    0 ≤ expect (r₁ a) (r₂ a) y 0 0 (cos (2*a)) (cos (4*a)) := by
  rw [center_equality ha]
  have w : 0 ≤ 1-cos (2*a)^2 := by nlinarith only [sin_sq_add_cos_sq (2*a),sq_nonneg (sin (2*a))]
  have := r₁_pos ha
  have := r₂_pos ha
  have := ca2_pos ha
  have := sub_nonneg.mpr (cos_mono ha hy)
  positivity

theorem inner_equality (ha : good a) (y : ℝ) :
    -expect (r₁ a) (r₂ a) y 0 a (cos (4*a)) (cos a) =
    (1-cos (2*a))^2*(1+2*cos (2*a))/(12*cos a) +
    r₁ a*cos a*(1-cos (2*a))*(cos y-cos a) +
    (r₂ a*(cos y-cos a) + r₁ a*(1-cos (2*a))*(3*cos (2*a)+2)/2)*
      (1-cos (y+a)) := by
  rw [expect_product,zero_sub,cos_neg,add_zero,c4]
  have := ca_pos ha
  unfold r₁ r₂
  rw [cos_two_mul]
  field_simp
  ring

theorem inner_pos (ha : good a) (hy : |y| ≤ a) :
    0 ≤ -expect (r₁ a) (r₂ a) y 0 a (cos (4*a)) (cos a) := by
  rw [inner_equality ha]
  have := ca_pos ha
  have := ca2_pos ha
  have := r₁_pos ha
  have := r₂_pos ha
  have := sub_nonneg.mpr (cos_le_one (2*a))
  have := sub_nonneg.mpr (cos_le_one (y+a))
  have := sub_nonneg.mpr (cos_mono ha hy)
  positivity

theorem expect_flip (p q y u w c d : ℝ) :
    expect p q y (-u) (-w) c d = expect p q (-y) u w c d := by
  simp only [expect_product,show -u - -w = -(u-w) by ring,
    show y + -u = -(-y+u) by ring,show y + -w = -(-y+w) by ring,cos_neg]

theorem weight_nn (ha : good a) (hy : |y| ≤ a) (i : Fin 5) :
    0 ≤ test a (goal a y) i / diag a i := by
  apply div_nonneg _ (diag_pos ha i).le
  rw [goal,test_vector]
  have h : |-y| ≤ a := by simpa using hy
  fin_cases i
  · change 0 ≤ expect (r₁ a) (r₂ a) y (-a) (-a) (cos a) (cos (3*a))
    rw [expect_flip]
    exact outer_pos ha _
  · change 0 ≤ -expect (r₁ a) (r₂ a) y 0 (-a) (cos (4*a)) (cos a)
    have eq := expect_flip (r₁ a) (r₂ a) y 0 a (cos (4*a)) (cos a)
    rw [neg_zero] at eq
    rw [eq]
    exact inner_pos ha h
  · exact center_pos ha hy
  · exact inner_pos ha hy
  · exact outer_pos ha y

#print axioms weight_nn
end N18.Majority.Five
