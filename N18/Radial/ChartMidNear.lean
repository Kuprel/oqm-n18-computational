import N18.Radial.ChartMidProductError

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


@[simp] theorem real_unit : real unit = 1 := div_self unit_cast.ne'
@[simp] theorem real_zero : real 0 = 0 := by simp [real]
@[simp] theorem real_add (a b : ℤ) : real (a+b) = real a + real b := by
  rw [real,Int.cast_add,add_div,real,real]
@[simp] theorem real_neg (a : ℤ) : real (-a) = -real a := by
  rw [real,Int.cast_neg,neg_div,real]
@[simp] theorem real_sub (a b : ℤ) : real (a-b) = real a - real b := by
  rw [real,Int.cast_sub,sub_div,real,real]
theorem real_mul (a b : ℤ) : real (a*b) = a * real b := by
  rw [real,Int.cast_mul,mul_div_assoc,real]

theorem real_mono : Monotone real := fun _ _ h =>
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) unit_cast.le

def Near (a : ℤ) (x k : ℝ) := |real a - x| ≤ k*tick

namespace Near
variable {a b : ℤ} {x y k l : ℝ}

theorem exact (a : ℤ) : Near a (real a) 0 := by simp [Near]
theorem mono (h : Near a x k) (e : k ≤ l) : Near a x l :=
  (show |real a-x| ≤ k*tick from h).trans (mul_le_mul_of_nonneg_right e tick_pos.le)
theorem pos (h : Near a x k) : 0 ≤ k :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) tick_pos
theorem neg (h : Near a x k) : Near (-a) (-x) k := by
  rw [Near,real_neg,show -real a - -x = -(real a - x) by ring,abs_neg]
  exact h
theorem add (h : Near a x k) (t : Near b y l) : Near (a+b) (x+y) (k+l) := by
  rw [Near,real_add,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h t)
theorem sub (h : Near a x k) (t : Near b y l) : Near (a-b) (x-y) (k+l) := by
  simpa only [sub_eq_add_neg] using h.add t.neg

theorem bound (h : Near a x k) {M N : ℝ} (hx : |x| ≤ M) (hp : M+k*tick ≤ N) :
    |real a| ≤ N := by
  calc
    _ = |x + (real a - x)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hx h).trans hp)

theorem mul (h : Near a x k) (t : Near b y l) {M N : ℝ}
    (hx : |x| ≤ M) (hb : |real b| ≤ N) :
    Near (product a b) (x*y) (1 + k*N + M*l) := by
  rw [Near]
  refine (abs_sub_le _ (real a * real b) _).trans ?_
  rw [show real a*real b-x*y = (real a-x)*real b + x*(real b-y) by ring]
  have u : |(real a-x)*real b| ≤ k*tick*N := by
    rw [abs_mul]
    exact mul_le_mul h hb (abs_nonneg _) (mul_nonneg h.pos tick_pos.le)
  have v : |x*(real b-y)| ≤ M*(l*tick) := by
    rw [abs_mul]
    exact mul_le_mul hx t (abs_nonneg _) ((abs_nonneg _).trans hx)
  exact (add_le_add (product_real _ _) ((abs_add_le _ _).trans
    (add_le_add u v))).trans_eq (by ring)

end Near

end
end N18.Radial.MidCalc
