import N18.Harmonic.Row
import N18.AngularArea

/-!
# Coordinates on the northern representative of an antipodal pair
-/
noncomputable section
namespace N18.Harmonic
open Radial Real MeasureTheory

def Z (x : E) := |height x|
def Y (x : E) := √(1-(Z x)^2)
def orient (z : ℝ) := if 0 ≤ z then (1:ℝ) else -1

theorem Z_nn (x : E) : 0 ≤ Z x := abs_nonneg _
theorem Z_le (x : E) : Z x ≤ 1 := height_bound x
theorem Y_nn (x : E) : 0 ≤ Y x := sqrt_nonneg _
theorem ZY (x : E) : Z x ^ 2 + Y x ^ 2 = 1 := by
  rw [Y,Real.sq_sqrt (by nlinarith only [Z_nn x,Z_le x])]
  ring

theorem orient_sq (z : ℝ) : (orient z)^2 = 1 := by unfold orient;split <;> norm_num
theorem orient_mul (z : ℝ) : orient z*z = |z| := by
  unfold orient
  split
  · rw [one_mul,abs_of_nonneg ‹_›]
  · rename_i h
    rw [neg_one_mul,abs_of_nonpos (le_of_not_ge h)]

structure Az where
  a : ℝ
  b : ℝ
  unit : a^2+b^2 = 1

def east : Az := ⟨1,0,by norm_num⟩
def Az.ortho (A : Az) : Az := ⟨-A.b,A.a,by rw [neg_sq,add_comm,A.unit]⟩
def Az.axial (A : Az) : Direction := ⟨A.a,A.b,0,by simp [A.unit]⟩

def Az.lin2 (A : Az) (x : E) := A.a*charge first x+A.b*charge second x
def Az.cs (A : Az) (x : E) := orient (height x)*A.lin2 x/(lengthMass x*Y x)
def Az.sn (A : Az) (x : E) := A.ortho.cs x

theorem flat_length (x : E) : charge first x^2 + charge second x^2 = (lengthMass x*Y x)^2 := by
  have h : charge first x^2 + charge second x^2 + charge pole x^2 = lengthMass x^2 := by
    unfold charge lengthMass
    linear_combination radial x^2*lin_square x
  rw [pole_eq] at h
  have hy := ZY x
  rw [Z,sq_abs] at hy
  linear_combination h - (lengthMass x)^2*hy

theorem Az.lin2_sq (A : Az) (x : E) :
    A.lin2 x ^ 2 + A.ortho.lin2 x ^ 2 = (lengthMass x*Y x)^2 := by
  simp only [lin2,ortho]
  linear_combination (charge first x^2 + charge second x^2)*A.unit + flat_length x

theorem Az.cs_mul (A : Az) (x : E) :
    lengthMass x*Y x*A.cs x = orient (height x)*A.lin2 x := by
  unfold cs
  by_cases h : lengthMass x*Y x = 0
  · have e : A.lin2 x = 0 := by
      have e' := A.lin2_sq x
      rw [h] at e'
      nlinarith only [e',sq_nonneg (A.ortho.lin2 x)]
    rw [e,mul_zero,zero_div,mul_zero]
  exact mul_div_cancel₀ _ h

theorem Az.cs_sn (A : Az) (x : E) (h : lengthMass x*Y x ≠ 0) :
    A.cs x^2+A.sn x^2=1 := by
  rw [sn,cs,cs,div_pow,div_pow,← add_div,mul_pow,mul_pow,orient_sq,one_mul,one_mul,
    A.lin2_sq,div_self (pow_ne_zero _ h)]

theorem Az.polar (A : Az) (x : E) : (A.cs x^2+A.sn x^2=1) ∨ (A.cs x=0 ∧ A.sn x=0) := by
  by_cases h : lengthMass x*Y x = 0
  · right
    simp only [sn,cs,h,div_zero,and_self]
  exact Or.inl (A.cs_sn _ h)

theorem Az.disk (A : Az) (x : E) : A.cs x^2+A.sn x^2 ≤ 1 := by
  rcases A.polar x with h|⟨h,e⟩
  · exact h.le
  simp [h,e]

theorem Az.bound (A : Az) (x : E) : |A.cs x| ≤ 1 := by
  nlinarith only [A.disk x,sq_nonneg (A.sn x),sq_abs (A.cs x),abs_nonneg (A.cs x)]

def Az.wave (A : Az) (x : E) := A.cs x^2-A.sn x^2
def Az.cross (A : Az) (x : E) := 2*A.cs x*A.sn x

theorem Az.second_norm (A : Az) (x : E) : A.wave x^2 + A.cross x^2 ≤ 1 := by
  rw [wave,cross,show (A.cs x^2-A.sn x^2)^2+(2*A.cs x*A.sn x)^2 = (A.cs x^2+A.sn x^2)^2 by ring]
  exact pow_le_one₀ (by positivity) (A.disk x)

theorem Az.wave_bound (A : Az) (x : E) : |A.wave x| ≤ 1 := by
  nlinarith only [A.second_norm x,sq_nonneg (A.cross x),sq_abs (A.wave x),abs_nonneg (A.wave x)]

def Az.X (A : Az) (m : Bool) (x : E) := ax m (A.cs x)
def Az.V (A : Az) (m : Bool) (x : E) := if m then A.wave x / dil m else 0
def Az.F (A : Az) (m : Bool) (x : E) := atomAt (Z x) (A.X m x) (A.V m x)

theorem Az.V_eq (A : Az) (m : Bool) (x : E) (h : lengthMass x*Y x ≠ 0) :
    A.V m x = ay m (A.cs x) := by
  have hw : A.wave x = 2*A.cs x ^ 2 - 1 := by unfold wave; linarith only [A.cs_sn x h]
  rw [V,ay,hw]

theorem Az.F_bound (A : Az) (m : Bool) (x : E) (i : Ix) : 0 ≤ A.F m x i ∧ A.F m x i ≤ 1 := by
  refine atomAt_bounds (Z_nn x) (Z_le x) ?_ ?_ _
  · rw [X,ax,abs_div,abs_of_pos (dil_pos _),div_le_one (dil_pos _)]
    exact (A.bound x).trans (dil_lower _)
  · unfold V
    split
    · rw [abs_div,abs_of_pos (dil_pos _),div_le_one (dil_pos _)]
      exact (A.wave_bound x).trans (dil_lower _)
    · norm_num

#print axioms Az.F_bound
theorem meas_Z : Measurable Z :=
  continuous_abs.measurable.comp ((continuous_lin pole).measurable.div measurable_norm)

theorem meas_Y : Measurable Y := by
  unfold Y
  exact Real.continuous_sqrt.measurable.comp (measurable_const.sub (meas_Z.pow_const 2))

theorem meas_length : Measurable lengthMass := by
  unfold lengthMass radial
  fun_prop

theorem orient_meas : Measurable orient :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem Az.meas_cs (A : Az) : Measurable A.cs := by
  have hz : Measurable height := (continuous_lin pole).measurable.div measurable_norm
  exact ((orient_meas.comp hz).mul ((measurable_const.mul (cont_charge first).measurable).add
    (measurable_const.mul (cont_charge second).measurable))).div (meas_length.mul meas_Y)

theorem Az.meas_X (A : Az) (m : Bool) : Measurable (A.X m) :=
  A.meas_cs.div measurable_const

theorem Az.meas_V (A : Az) (m : Bool) : Measurable (A.V m) := by
  unfold V
  split
  · exact ((A.meas_cs.pow_const 2).sub (A.ortho.meas_cs.pow_const 2)).div measurable_const
  · exact measurable_const

theorem Az.meas_F (A : Az) (m : Bool) (i : Ix) : Measurable (fun x => A.F m x i) := by
  have h := (tent_continuous i.1).measurable.comp meas_Z
  have hx := A.meas_X m
  have hv := A.meas_V m
  refine Measurable.mul ?_ h
  unfold phi
  fun_prop

theorem Az.int_F (A : Az) (m : Bool) (i : Ix) :
    Integrable (fun x => lengthMass x * A.F m x i) := by
  refine lengthMass_int.mono' (meas_length.mul (A.meas_F m i)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨h,h'⟩ := A.F_bound m x i
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (length_nonneg _) h)]
  exact mul_le_of_le_one_right (length_nonneg _) h'

#print axioms Az.int_F

end N18.Harmonic
