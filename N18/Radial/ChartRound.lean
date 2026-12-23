import N18.Radial.ChartInc

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed
open Real

theorem real_one : real unit = 1 := div_self unit_cast.ne'
theorem real_zero : real 0 = 0 := by simp [real]

theorem real_min (a b : ℤ) : real (min a b) = min (real a) (real b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (real_le h)]
  · rw [min_eq_right h,min_eq_right (real_le h)]

theorem real_max (a b : ℤ) : real (max a b) = max (real a) (real b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (real_le h)]
  · rw [max_eq_left h,max_eq_left (real_le h)]

theorem real_sub (a b : ℤ) : real (a-b) = real a - real b := by
  rw [sub_eq_add_neg,real_add,real_neg,sub_eq_add_neg]

def prodUp (a b : ℤ) := up (a*b) unit

theorem prod_le {a b : ℤ} {x y : ℝ} (hx : x ≤ real a) (hy : y ≤ real b)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) : x*y ≤ real (prodUp a b) :=
  (mul_le_mul hx hy hy' (hx'.trans hx)).trans (product a b).2

namespace Interval
variable {X Y : Interval} {x y : ℝ}

def point (a : ℤ) : Interval := ⟨a,a⟩

theorem point_ok (a : ℤ) : (point a).Holds (real a) := ⟨le_rfl,le_rfl⟩

def rise (X D : Interval) := point (min unit (X.b+D.b))

theorem rise_le (h : X.Holds x) (g : Y.Holds y) :
    min 1 (x+y) ≤ real (min unit (X.b+Y.b)) := by
  rw [real_min,real_one,real_add]
  exact min_le_min le_rfl (add_le_add h.2 g.2)

def cutoff (X : Interval) : Interval := ⟨min unit X.a,min unit X.b⟩

theorem Holds.cutoff (h : X.Holds x) : X.cutoff.Holds (min 1 x) := by
  simp only [Holds,Interval.cutoff,mem_Icc,real_min,real_one]
  exact ⟨min_le_min le_rfl h.1,min_le_min le_rfl h.2⟩

end Interval
end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
