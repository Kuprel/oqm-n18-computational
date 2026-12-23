import N18.Radial.ChartCharges

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

def mass (w : ℤ) := (w:ℝ) / Fixed.Circle.scale

theorem mass_ok (w : ℤ) : mass w = (Circle.val w:ℝ) := by
  rw [Circle.val,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  rfl

theorem mass_le {x y : ℤ} (h : x ≤ y) : mass x ≤ mass y :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) Circle.scale_pos.le

theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_nn {x : ℤ} (h : 0 ≤ x) : 0 ≤ mass x := mass_zero.ge.trans (mass_le h)

theorem mass_pos {x : ℤ} (h : 0 < x) : 0 < mass x :=
  div_pos (Int.cast_pos.mpr h) Circle.scale_pos

theorem mass_add (x y : ℤ) : mass (x+y) = mass x + mass y := by
  simp only [mass,Int.cast_add,add_div]

theorem mass_sub (x y : ℤ) : mass (x-y) = mass x - mass y := by
  simp only [mass,Int.cast_sub,sub_div]

theorem product (x y : ℤ) : mass x * real y ≤ mass (prodUp x y) := by
  rw [mass,real,mass,prodUp,div_mul_div_comm,← Int.cast_mul]
  rw [div_le_div_iff₀ (mul_pos Circle.scale_pos unit_cast) Circle.scale_pos,
    mul_comm (Fixed.Circle.scale:ℝ) (Fixed.unit:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_up _ unit_pos) Circle.scale_pos.le

theorem real_sum {I : Type} [Fintype I] (f : I → ℤ) :
    real (∑ i, f i) = ∑ i, real (f i) := by
  simp [real,Int.cast_sum,Finset.sum_div]

theorem mass_sum {I : Type} [Fintype I] (f : I → ℤ) :
    mass (∑ i, f i) = ∑ i, mass (f i) := by
  simp [mass,Int.cast_sum,Finset.sum_div]

theorem sum_product {I : Type} [Fintype I] (f g : I → ℤ) :
    (∑ i, real (f i) * real (g i)) ≤ real (up (∑ i, f i*g i) Fixed.unit) := by
  simp only [real,div_mul_div_comm,← Int.cast_mul,← sum_div,← Int.cast_sum]
  rw [Int.cast_mul,div_le_div_iff₀ (mul_pos unit_cast unit_cast) unit_cast,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_up _ unit_pos) unit_cast.le

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
