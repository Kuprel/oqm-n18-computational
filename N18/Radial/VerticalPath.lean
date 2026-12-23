import N18.Radial.ResponseLaw
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def length (w : Direction) (s : ℝ) := Real.sqrt (1+s^2*(1-w.z^2))

theorem radius_sq (w : Direction) : 0 ≤ 1-w.z^2 := by
  linarith only [w.unit,sq_nonneg w.x,sq_nonneg w.y]

theorem length_sq (w : Direction) (s : ℝ) :
    length w s ^ 2 = 1+s^2*(1-w.z^2) :=
  Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (sq_nonneg s) (radius_sq w)))

theorem length_bounds (w : Direction) (s : ℝ) :
    1 ≤ length w s ∧ length w s ≤ 1+|s| := by
  have h := length_sq w s
  have hn : 0 ≤ length w s := Real.sqrt_nonneg _
  constructor
  · nlinarith only [h,hn,mul_nonneg (sq_nonneg s) (radius_sq w)]
  · nlinarith only [h,hn,sq_abs s, abs_nonneg s,mul_nonneg (sq_nonneg s) (sq_nonneg w.z)]

@[simp] theorem length_zero (w : Direction) : length w 0 = 1 := by simp [length]

theorem length_deriv (w : Direction) : HasDerivAt (length w) 0 0 := by
  have h : HasDerivAt (fun s : ℝ => 1+s^2*(1-w.z^2)) 0 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (1-w.z^2)).const_add 1)
  unfold length
  simpa using h.sqrt (by simp)

/-- Move on the unit sphere in the projected vertical direction. -/
def move (w : Direction) (s : ℝ) : Direction where
  x := ((1-s*w.z)*w.x)/length w s
  y := ((1-s*w.z)*w.y)/length w s
  z := ((1-s*w.z)*w.z+s)/length w s
  unit := by
    have hp : 0 < length w s := lt_of_lt_of_le zero_lt_one (length_bounds w s).1
    field_simp
    rw [length_sq]
    linear_combination (1-s*w.z)^2 * w.unit

theorem move_dot (w v : Direction) (s : ℝ) :
    dot (move w s) v =
      (dot w v + s*(v.z-w.z*dot w v))/length w s := by
  unfold dot move
  dsimp only
  ring

@[simp] theorem move_dot_zero (w v : Direction) : dot (move w 0) v = dot w v := by
  simp [move_dot]

theorem move_deriv (w v : Direction) :
    HasDerivAt (fun s => dot (move w s) v) (v.z-w.z*dot w v) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (v.z-w.z*dot w v)).const_add
    (dot w v)).div (length_deriv w) (by simp)
  simp_rw [move_dot]
  simp only [length_zero,zero_mul,add_zero,mul_one,one_mul,mul_zero,sub_zero,one_pow,div_one] at h
  exact h

theorem move_estimate (w v : Direction) (s : ℝ) :
    |dot (move w s) v-dot w v| ≤ 3*|s| := by
  have hx : |dot w v| ≤ 1 := abs_le.mpr (dot_bounds w v)
  have ha : |v.z-w.z*dot w v| ≤ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hw : |w.z| ≤ 1 := abs_le.mpr w.z_bounds
    linarith only [abs_le.mpr v.z_bounds, mul_le_mul hw hx (abs_nonneg _) zero_le_one]
  obtain ⟨hl,hr⟩ := length_bounds w s
  have hp : 0 < length w s := lt_of_lt_of_le zero_lt_one hl
  have h₁ := mul_le_mul_of_nonneg_left ha (abs_nonneg s)
  have h₂ := mul_le_mul hx (show length w s - 1 ≤ |s| by linarith only [hr])
    (sub_nonneg.mpr hl) zero_le_one
  rw [move_dot,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show dot w v+s*(v.z-w.z*dot w v)-length w s*dot w v =
    s*(v.z-w.z*dot w v)-dot w v*(length w s-1) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl (abs_nonneg s)]

end
end N18.Interpolation.LabelLaw
