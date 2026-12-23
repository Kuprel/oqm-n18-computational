import N18.Harmonic.Orbit

/-!
# Matching the spherical price to the steering demand
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory Real

structure Axis (u : Direction) where
  A : Az
  h : ℝ
  pos : 0 ≤ h
  unit : |u.z|^2+h^2 = 1
  horizontal : h*A.a = orient u.z*u.x
  vertical : h*A.b = -(orient u.z*u.y)

theorem axis_exists (u : Direction) : Nonempty (Axis u) := by
  let h := √(u.x^2+u.y^2)
  have hp : 0 ≤ h := sqrt_nonneg _
  have he : h^2 = u.x^2+u.y^2 := sq_sqrt (by positivity)
  have ht : |u.z|^2+h^2=1 := by rw [sq_abs,he,add_comm,u.unit]
  rcases eq_or_lt_of_le hp with h₀|h₀
  · have x : u.x=0 := by nlinarith only [he,h₀,sq_nonneg u.y]
    have y : u.y=0 := by nlinarith only [he,h₀,sq_nonneg u.x]
    exact ⟨⟨east,h,hp,ht,by rw [x,← h₀,zero_mul,mul_zero],by rw [y,← h₀];ring⟩⟩
  let a := orient u.z*u.x/h
  let b := -(orient u.z*u.y)/h
  have e : a^2+b^2=1 := by
    unfold a b
    rw [div_pow,div_pow,← add_div,neg_sq,mul_pow,mul_pow,orient_sq,one_mul,one_mul,
      ← he,div_self (pow_ne_zero _ h₀.ne')]
  exact ⟨⟨⟨a,b,e⟩,h,hp,ht,mul_div_cancel₀ _ h₀.ne',mul_div_cancel₀ _ h₀.ne'⟩⟩

def need (p : ℝ) (u : Direction) (j : Bool) (x : E) :=
  if j then remainder p u x else remainder p u x + 2*bias p*|charge pole x|

theorem need_int (p : ℝ) (u : Direction) (j : Bool) : Integrable (need p u j) := by
  cases j
  · exact (remainder_int p u).add ((int_charge pole).abs.const_mul _)
  · exact remainder_int p u

variable {u : Direction} {p : ℝ}

theorem need_nn (hp : 1/2 < p) (u : Direction) (j : Bool) (x : E) : 0 ≤ need p u j x := by
  have h : 0 ≤ remainder p u x := le_max_right ..
  unfold need
  split
  · exact h
  · exact add_nonneg h (mul_nonneg (mul_nonneg (by norm_num) (bias_pos hp).le) (abs_nonneg _))

theorem need_total (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    (∫ x, need p u false x) + (∫ x, need p u true x) = 2*Radial.total pole := by
  simp only [need,Bool.false_eq_true,↓reduceIte]
  rw [integral_add (remainder_int _ _) ((int_charge pole).abs.const_mul _),integral_const_mul,
    remainder_total hp hq]
  unfold Radial.total
  ring

theorem Axis.projection (a : Axis u) (p : ℝ) (x : E) :
    |amp p u x| = lengthMass x *
      abs (|u.z| * Z x + scale p*a.h*Y x*a.A.cs x) := by
  have e : lengthMass x * (|u.z| * Z x + scale p*a.h*Y x*a.A.cs x) =
      orient u.z * orient (height x) * amp p u x := by
    have b : a.h*a.A.lin2 x = orient u.z*(u.x*charge first x-u.y*charge second x) := by
      rw [Az.lin2,mul_add,← mul_assoc,← mul_assoc,a.horizontal,a.vertical]
      ring
    unfold Z amp
    rw [← orient_mul u.z,← orient_mul (height x),pole_eq]
    linear_combination scale p * a.h * a.A.cs_mul x + scale p * orient (height x) * b
  have ha : ∀ t, |orient t| = 1 := fun t => by unfold orient;split <;> simp
  have hh := congrArg abs e
  rw [abs_mul,abs_of_nonneg (length_nonneg x),abs_mul,abs_mul,ha,ha,one_mul,one_mul] at hh
  exact hh.symm

theorem need_formula (a : Axis u) (p : ℝ) (j : Bool) (x : E) :
    need p u j x = lengthMass x *
      quoteAt j (bias p*Z x) (|u.z| * Z x + scale p*a.h*Y x*a.A.cs x) := by
  have he : |charge pole x| = lengthMass x*Z x := by
    rw [Z,pole_eq,abs_mul,abs_of_nonneg (length_nonneg _)]
  unfold need remainder
  have aux (L a v : ℝ) (h : 0 ≤ L) :
      max (L*|v|-L*a) 0 = L*(max a |v|-a) := by
    rw [mul_sub,mul_max_of_nonneg _ _ h]
    rcases le_total a |v| with e|e
    · have he := mul_le_mul_of_nonneg_left e h
      rw [max_eq_right he,max_eq_left (sub_nonneg.mpr he)]
    · have he := mul_le_mul_of_nonneg_left e h
      rw [max_eq_left he,max_eq_right (sub_nonpos.mpr he),sub_self]
  rw [a.projection,he,mul_left_comm (bias p),aux _ _ _ (length_nonneg _)]
  cases j <;> simp only [quoteAt,sg,Bool.false_eq_true,↓reduceIte] <;> ring

theorem need_demand (a : Axis u) (p : ℝ) (m j : Bool) (x : E) :
    need p u j x = lengthMass x *
      demand j (dil m) (bias p) (scale p) |u.z| a.h (Z x) (Y x) (a.A.X m x) := by
  rw [need_formula a,demand,Az.X,ax,mul_assoc _ (dil m),
    mul_div_cancel₀ _ (dil_pos m).ne']

#print axioms need_demand
end N18.Harmonic
