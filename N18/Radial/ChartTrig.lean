import N18.Radial.ChartShift

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle
open Real

def sc (a : ℤ) : Interval × Interval :=
  let p := approx (val a)
  ((Interval.pad (round p.2) 6).intersect ⟨0,unit⟩,
    (Interval.pad (round p.1) 6).intersect ⟨-unit,unit⟩)

theorem sc_ok {a : ℤ} {x : ℝ} (ha : captures a 4 x) (hx : x ∈ Icc (0:ℝ) π) :
    (sc a).1.Holds (sin x) ∧ (sc a).2.Holds (cos x) := by
  have d : |x - (val a:ℝ)| ≤ (4:ℝ)/scale := by simpa using ha.dist
  have b : |val a| ≤ 4 := by
    have m : (4:ℝ)/scale ≤ 1/4 := by norm_num [scale]
    have f : |(val a:ℝ)| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,hx.1,hx.2,pi_lt_d2,m]
    exact_mod_cast f
  have u : real unit = 1 := div_self unit_cast.ne'
  have z : real 0 = 0 := by simp [real]
  constructor
  · apply Interval.Holds.inter (shifted ((abs_sin_sub_sin_le _ _).trans d) (sin_ok b)).enclose
    simp only [Interval.Holds,mem_Icc,z,u]
    exact ⟨sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2,sin_le_one _⟩
  · apply Interval.Holds.inter (shifted ((abs_cos_sub_cos_le _ _).trans d) (cos_ok b)).enclose
    simp only [Interval.Holds,mem_Icc,real_neg,u]
    exact abs_le.mp (abs_cos_le_one _)

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball
