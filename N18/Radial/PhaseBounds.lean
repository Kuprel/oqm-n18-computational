import N18.Radial.PhaseRotation

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase

theorem cos_sq (R S : Frame) : cosine R S^2 + sine R S^2 ≤ 1 := by
  rcases norm R S with e|e <;> linarith

theorem abs_diff {a b : ℝ} (h : a^2+b^2 ≤ 1) : |a^2-b^2| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [sq_nonneg a],by linarith [sq_nonneg b]⟩

theorem cos_bound (R S : Frame) : |cosine R S| ≤ 1 := by
  nlinarith only [sq_nonneg (sine R S),cos_sq R S,sq_abs (cosine R S)]

theorem two_bound (R S : Frame) : |twice R S| ≤ 1 := abs_diff (cos_sq R S)

theorem four_bound (R S : Frame) : |four R S| ≤ 1 := by
  apply abs_diff
  rw [twice,show (cosine R S^2 - sine R S^2)^2 + (2*cosine R S*sine R S)^2 =
    (cosine R S^2+sine R S^2)^2 by ring]
  exact pow_le_one₀ (by positivity) (cos_sq R S)

def curve (R S : Frame) := 1-(5/4)*twice R S+(1/4)*four R S

theorem curve_range (R S : Frame) : 0 ≤ curve R S ∧ curve R S ≤ 5/2 := by
  have ht := abs_le.mp (two_bound R S)
  have hf := abs_le.mp (four_bound R S)
  unfold curve
  refine ⟨?_,by linarith⟩
  have he : four R S = 2*(twice R S)^2 - (cosine R S^2+sine R S^2)^2 := by
    unfold four twice
    ring
  have h := pow_le_one₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) (cos_sq R S) (n:=2)
  rw [he]
  nlinarith only [h,ht.2,sq_nonneg (1-twice R S)]

def extra (k : Bool) : ℝ := if k then 1/4 else 0

def pattern (k : Bool) (R S : Frame) :=
  1-(1+extra k)*twice R S+extra k*four R S

theorem pattern_range (k : Bool) (R S : Frame) :
    0 ≤ pattern k R S ∧ pattern k R S ≤ 5/2 := by
  cases k
  · have h := abs_le.mp (two_bound R S)
    simp only [pattern,extra,Bool.false_eq_true,if_false]
    constructor <;> linarith
  · simpa only [pattern,extra,if_true,show (1:ℝ)+1/4=5/4 by norm_num,curve] using
      curve_range R S

def angular (k : Bool) (A B C : ℝ) (R S : Frame) :=
  A*(1+cosine R S)+B*(1-cosine R S)+C*pattern k R S

theorem angular_range (k : Bool) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (R S : Frame) :
    0 ≤ angular k A B C R S ∧ angular k A B C R S ≤ 2*A+2*B+5/2*C := by
  have ⟨hl,hr⟩ := abs_le.mp (cos_bound R S)
  have ⟨hi,hj⟩ := pattern_range k R S
  unfold angular
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb (by linarith)))
      (mul_nonneg hc hi)
  · linarith only [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_left hl hb,
      mul_le_mul_of_nonneg_left hj hc]

variable {X : Type} [MeasurableSpace X] {a b : X → Frame}

theorem cos_meas (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => cosine (a x) (b x) :=
  ((x_meas.comp ha).mul (x_meas.comp hb)).add ((y_meas.comp ha).mul (y_meas.comp hb))

theorem sin_meas (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => sine (a x) (b x) :=
  ((y_meas.comp ha).mul (x_meas.comp hb)).sub ((x_meas.comp ha).mul (y_meas.comp hb))

theorem two_meas (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => twice (a x) (b x) :=
  ((cos_meas ha hb).pow_const 2).sub ((sin_meas ha hb).pow_const 2)

theorem four_meas (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => four (a x) (b x) :=
  ((two_meas ha hb).pow_const 2).sub
    (((measurable_const.mul (cos_meas ha hb)).mul (sin_meas ha hb)).pow_const 2)

theorem angular_meas (k : Bool) (ha : Measurable a) (hb : Measurable b) (A B C : ℝ) :
    Measurable fun x => angular k A B C (a x) (b x) := by
  have hc := cos_meas ha hb
  have ht := two_meas ha hb
  have hf := four_meas ha hb
  unfold angular pattern
  fun_prop

end Phase

end
end N18.Interpolation.LabelLaw.Ball
