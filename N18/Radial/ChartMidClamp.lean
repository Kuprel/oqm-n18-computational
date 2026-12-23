import N18.Radial.ChartMidTaylorSum
import N18.Radial.ChartMidFloor

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open N18.Interpolation.Shells.Moment

theorem clamp_ok (a : ℤ) : |real (clamp a)| ≤ 1 := by
  rw [abs_le]
  have u := real_mono (le_max_left (-unit) (min unit a))
  have v := real_mono (max_le (show -unit ≤ unit by decide) (min_le_left unit a))
  simp only [real_neg,real_unit] at u v
  exact ⟨u,v⟩

theorem Near.clamp {a : ℤ} {x k : ℝ} (h : Near a x k) (hx : |x| ≤ 1) :
    Near (MidCalc.clamp a) x k := by
  have hi := h.pos
  have ho := mul_nonneg hi tick_pos.le
  rw [Near,abs_le] at h ⊢
  rw [abs_le] at hx
  unfold MidCalc.clamp
  rcases le_total unit a with e|e
  · have g := real_mono e
    rw [real_unit] at g
    rw [min_eq_left e,max_eq_right (show -unit ≤ unit by decide),real_unit]
    constructor <;> linarith
  rw [min_eq_right e]
  rcases le_total (-unit) a with t|t
  · rw [max_eq_right t]
    exact h
  have g := real_mono t
  rw [real_neg,real_unit] at g
  rw [max_eq_left t,real_neg,real_unit]
  constructor <;> linarith

theorem ratio (a : ℤ) {b : ℤ} (hb : 0 < b) :
    Near (a*unit/b) ((a:ℝ)/b) 1 := by
  have e := floor_gap (a*unit) b hb
  have h₀ := unit_cast
  rw [Int.cast_mul,mul_div_right_comm] at e
  rw [Near,abs_le,tick,real]
  generalize (a:ℝ)/b = t at e ⊢
  constructor <;> field_simp <;> linarith only [e.1,e.2]

theorem Near.link {a : ℤ} {x y k l : ℝ} (h : Near a x k) (e : |x-y| ≤ l*tick) :
    Near a y (k+l) := by
  rw [Near,add_mul]
  exact (abs_sub_le _ x _).trans (add_le_add h e)

theorem rational_round {x : ℚ} {a b : ℤ} (h : (a:ℚ) = x * b) (hb : 0 < b) :
    Near (a*unit/b) x 1 := by
  have e : (a:ℚ)/b = x :=
    (div_eq_iff (by positivity : (b:ℚ) ≠ 0)).mpr h
  have u := congrArg (fun p : ℚ => (p:ℝ)) e
  push_cast at u
  exact u ▸ ratio a hb

end
end N18.Radial.MidCalc
