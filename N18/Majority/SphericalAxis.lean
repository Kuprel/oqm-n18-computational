import N18.Majority.SphericalRadial

/-! # Rotation of a linear form in the horizontal plane -/
noncomputable section
namespace N18.Majority.Spherical
open Real MeasureTheory
open Radial (E lengthMass total length_nonneg)
open Harmonic (orient orient_sq orient_mul Z)

def test (a b d z θ : ℝ) :=
  |a * radius z * cos θ + b * radius z * sin θ + d * z|

def axis (a b d : ℝ) (x : E) :=
  |a * Radial.charge first x + b * Radial.charge second x + d * Radial.charge pole x|

def spun (a b d θ : ℝ) :=
  axis (a * cos θ + b * sin θ) (b * cos θ - a * sin θ) d

theorem axis_mean (a b d : ℝ) :
    Integrable (axis a b d) ∧
    (∫ x, axis a b d x) = √(a^2+b^2+d^2) * total pole := by
  let r := √(a^2+b^2+d^2)
  have h : 0 ≤ r := sqrt_nonneg _
  have hr : r^2 = a^2+b^2+d^2 := sq_sqrt (by positivity)
  rcases h.eq_or_lt with z|p
  · have ha : a = 0 := by nlinarith only [hr,z,sq_nonneg b,sq_nonneg d]
    have hb : b = 0 := by nlinarith only [hr,z,sq_nonneg a,sq_nonneg d]
    have hd : d = 0 := by nlinarith only [hr,z,sq_nonneg a,sq_nonneg b]
    unfold axis
    simp [ha,hb,hd]
  let u : Direction := ⟨a/r,b/r,d/r,by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,← hr,div_self (pow_ne_zero _ p.ne')]⟩
  have e : axis a b d = fun x => r * |Radial.charge u x| := by
    funext x
    rw [← abs_of_nonneg h,← abs_mul,Radial.linear_charge]
    change _ = |r * (a/r * _ + b/r * _ + d/r * _)|
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,
      mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
    rfl
  rw [e]
  refine ⟨(Radial.int_charge u).abs.const_mul r,?_⟩
  rw [integral_const_mul]
  exact congrArg (r * ·) (Radial.total_eq u pole)

theorem spun_mean (a b d θ : ℝ) :
    Integrable (spun a b d θ) ∧
    (∫ x, spun a b d θ x) = √(a^2+b^2+d^2) * total pole := by
  have k : (a * cos θ + b * sin θ)^2 + (b * cos θ - a * sin θ)^2 =
      a^2+b^2 := by linear_combination (a^2+b^2)*sin_sq_add_cos_sq θ
  simpa only [spun,k] using axis_mean (a * cos θ + b * sin θ) (b * cos θ - a * sin θ) d

/-- Even if the horizontal projection vanishes, a single phase works for
all angles in this orbit. -/
theorem phase_exists (x : E) : ∃ φ : ℝ,
    lengthMass x * radius (Z x) * cos φ = orient (Radial.height x) * Radial.charge first x ∧
    lengthMass x * radius (Z x) * sin φ = orient (Radial.height x) * Radial.charge second x := by
  let c := orient (Radial.height x)
  let v : ℂ := ⟨c * Radial.charge first x, c * Radial.charge second x⟩
  have k : ‖v‖^2 = (lengthMass x * radius (Z x))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq]
    change (c * Radial.charge first x)^2 + (c * Radial.charge second x)^2 = _
    rw [mul_pow,mul_pow c,show c^2=1 from orient_sq _,one_mul,one_mul]
    exact Harmonic.flat_length _
  have e : lengthMass x * radius (Z x) = ‖v‖ :=
    (sq_eq_sq₀ (mul_nonneg (length_nonneg x) (radius_pos _)) (norm_nonneg _)).mp k.symm
  rw [e]
  exact ⟨v.arg,Complex.norm_mul_cos_arg v,Complex.norm_mul_sin_arg v⟩

theorem phase_formula (a b d : ℝ) (x : E) :
    ∃ φ, ∀ θ, spun a b d θ x = lengthMass x * test a b d (Z x) (θ+φ) := by
  obtain ⟨φ,h,k⟩ := phase_exists x
  have p : lengthMass x * Z x = orient (Radial.height x) * Radial.charge pole x := by
    rw [Radial.pole_eq,mul_left_comm (orient _),orient_mul]
    rfl
  have hv : |orient (Radial.height x)| = 1 := by unfold orient;split <;> simp
  refine ⟨φ,fun θ => ?_⟩
  rw [spun,axis,test,← one_mul |(a * cos θ + b * sin θ)*Radial.charge first x +
    (b * cos θ-a * sin θ)*Radial.charge second x+d*Radial.charge pole x|,← hv,← abs_mul,
    ← abs_of_nonneg (length_nonneg x),← abs_mul,cos_add,sin_add]
  congr 1
  linear_combination -(a * cos θ+b * sin θ)*h - (b * cos θ-a * sin θ)*k - d*p

#print axioms phase_formula
#print axioms spun_mean
end N18.Majority.Spherical
