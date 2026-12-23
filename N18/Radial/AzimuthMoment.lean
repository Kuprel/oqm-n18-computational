import N18.Radial.Spin

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


def moment (n : ℕ) (h : ℝ → ℝ) := ∫ R, (east R)^n*h (zed R) ∂uniform

def ratio (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)+2)

def cosine : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n+2 => ratio n * cosine n

theorem cosine_odd (n : ℕ) : cosine (2*n+1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega,cosine,ih,mul_zero]

theorem first_zero (h : ℝ → ℝ) : moment 1 h = 0 := by
  obtain ⟨L,k⟩ := turn_around Real.pi
  have he (R : Frame) : east (L*R) = -east R := by simp [(k R).1,coord]
  have e := N18.Frames.change L (fun R => east R*h (zed R))
  simp only [he,(k _).2.2,neg_mul,integral_neg] at e
  simp only [moment,pow_one]
  linarith only [e]

variable {h : ℝ → ℝ}

def grow (h : ℝ → ℝ) (z : ℝ) := (1-z^2)*h z

theorem grow_int (hi : Integrable (fun R => h (zed R)) uniform) :
    Integrable (fun R => grow h (zed R)) uniform := by
  have hz := zed_cont
  exact times_weight (f := fun R => 1-(zed R)^2) (h := h) (by fun_prop) hi

theorem mp_int (n : ℕ) (hi : Integrable (fun R => h (zed R)) uniform) :
    Integrable (fun R => (east R)^n*h (zed R)) uniform :=
  times_weight (f := fun R => (east R)^n) (h := h) (east_cont.pow n) hi

theorem reduce_eq (n : ℕ) (hi : Integrable (fun R => h (zed R)) uniform) :
    ((n:ℝ)+1)*moment n (grow h)-((n:ℝ)+2)*moment (n+2) h = 0 := by
  unfold moment
  rw [← integral_const_mul,← integral_const_mul,← integral_sub
    ((mp_int n (grow_int hi)).const_mul _) ((mp_int (n+2) hi).const_mul _)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun R => ?_)) (speed_zero n hi)
  simp only [speed,grow,sub_mul,mul_assoc]

theorem reduce_moment (n : ℕ) (hi : Integrable (fun R => h (zed R)) uniform) :
    moment (n+2) h = (ratio n:ℝ) * moment n (grow h) := by
  have hq := reduce_eq n hi
  unfold ratio
  push_cast
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linarith only [hq]

theorem formula (n : ℕ) (hi : Integrable (fun R => h (zed R)) uniform) :
    moment n h = (cosine n:ℝ) *
      ∫ R, (1-(zed R)^2)^(n/2)*h (zed R) ∂uniform := by
  induction n using Nat.twoStepInduction generalizing h with
  | zero => simp only [moment,cosine,Rat.cast_one,pow_zero,one_mul,Nat.zero_div]
  | one => rw [first_zero,cosine,Rat.cast_zero,zero_mul]
  | more n ih _ =>
    rw [reduce_moment n hi,ih (h := grow h) (grow_int hi),cosine,Rat.cast_mul,
      mul_assoc,show (n+2)/2=n/2+1 by omega]
    simp only [grow,pow_succ,mul_assoc]

end
end N18.Interpolation.LabelLaw.Ball
