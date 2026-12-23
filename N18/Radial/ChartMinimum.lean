import N18.Radial.ChartBalanceBlend

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


def quadratic (a b c x : ℝ) := a*x^2+b*x+c

namespace Quadratic
variable {a b c l h x : ℝ}

theorem concave (hl : 0 ≤ quadratic a b c l) (hh : 0 ≤ quadratic a b c h)
    (ha : a ≤ 0) (hx : x ∈ Icc l h) : 0 ≤ quadratic a b c x := by
  obtain ⟨y,hy,e⟩ := Chart.Series.exists_blend hx
  have p := blend_nonneg hy.1 hy.2 hl hh
  have n := mul_nonneg_of_nonpos_of_nonpos ha
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hy.1 (sub_nonpos.mpr hy.2)) (sq_nonneg (l-h)))
  rw [← e]
  simp only [quadratic,blend] at p ⊢
  linarith only [p,n]

theorem minimum (hl : 0 ≤ quadratic a b c l) (hh : 0 ≤ quadratic a b c h)
    (ht : a ≤ 0 ∨ 0 ≤ 2*a*l+b ∨ 2*a*h+b ≤ 0 ∨ b^2 ≤ 4*a*c)
    (hx : x ∈ Icc l h) : 0 ≤ quadratic a b c x := by
  rcases le_or_gt a 0 with e|e
  · exact concave hl hh e hx
  rw [quadratic] at hl hh ⊢
  rcases ht.resolve_left e.not_ge with g|g|g
  · linarith only [hl,mul_nonneg g (sub_nonneg.mpr hx.1),
      mul_nonneg e.le (sq_nonneg (x-l))]
  · linarith only [hh,mul_nonneg_of_nonpos_of_nonpos g (sub_nonpos.mpr hx.2),
      mul_nonneg e.le (sq_nonneg (x-h))]
  · apply nonneg_of_mul_nonneg_right _ e
    linarith only [g,sq_nonneg (2*a*x+b)]

end Quadratic
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
