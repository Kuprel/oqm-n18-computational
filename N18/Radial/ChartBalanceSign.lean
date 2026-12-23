import N18.Radial.ChartBalanceGram

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


variable {c z t x r : ℝ} (h : Project c z t x r)

include h

theorem Project.norm : (r^2*(1-x^2) + (z-r*x)^2) ≤ 1-x^2 := by
  have e := h.bound
  unfold gram at e
  linarith only [e]

theorem Project.schur (u v : ℝ) :
    (r*u+(z-r*x)*v)^2 ≤ u^2+(1-x^2)*v^2 := by
  have le : 0 ≤ 1-x^2 := by
    have k := pow_le_pow_left₀ (abs_nonneg _) h.coord 2
    rw [sq_abs] at k
    linarith only [k]
  rcases le.eq_or_lt with he|he
  · have p : z-r*x = 0 := by
      have e := h.norm
      rw [← he,mul_zero,zero_add] at e
      nlinarith only [e]
    rw [p,← he,zero_mul,add_zero,zero_mul,add_zero,mul_pow]
    have k := pow_le_pow_left₀ (abs_nonneg _) h.axis 2
    rw [sq_abs] at k
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [k])
  · have y : 0 ≤ u^2+(1-x^2)*v^2 := by positivity
    apply (mul_le_mul_iff_right₀ he).mp
    linarith only [mul_le_mul_of_nonneg_right h.norm y,
      sq_nonneg ((z-r*x)*u-(1-x^2)*r*v)]

theorem Project.ordinary {p : Ball.Data} (hp : p.Signs) :
    ∃ a : ℝ, 0 ≤ a ∧ (Three.ofData p true).eval x z r = x*a := by
  have f : (Three.ofData p true).eval x z r =
      Power.val x p.R-(r*Power.val x p.U+(z-r*x)*Power.val x p.V) := by
    simp only [Three.ofData,if_true,Three.eval,Power.val_scale,Power.val_sub,Power.val,
      Rat.cast_zero,Rat.cast_neg,Rat.cast_one]
    ring
  have hx := abs_le.mp h.coord
  obtain ⟨a,ha,he⟩ := hp.radial x hx
  have g := (h.schur (Power.val x p.U) (Power.val x p.V)).trans (hp.gap x hx)
  rw [he] at g
  rw [f]
  by_cases hz : x = 0
  · subst x
    refine ⟨0,le_rfl,?_⟩
    rw [mul_zero,zero_mul] at he
    rw [zero_mul] at g
    rw [mul_zero]
    nlinarith only [g,he]
  · let m := r*Power.val x p.U+(z-r*x)*Power.val x p.V
    refine ⟨(Power.val x p.R-m)/x,?_,(mul_div_cancel₀ _ hz).symm⟩
    rcases lt_or_gt_of_ne hz with l|l
    · have e : -m ≤ -(x*a) := by
        apply le_of_sq_le_sq
        · rw [neg_sq,neg_sq]
          exact g
        · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg l.le ha)
      exact div_nonneg_of_nonpos
        (by linarith only [e,he,mul_nonpos_of_nonneg_of_nonpos hp.nonneg l.le]) l.le
    · have e : m ≤ x*a := le_of_sq_le_sq g (mul_nonneg l.le ha)
      exact div_nonneg (by linarith only [e,he,mul_nonneg hp.nonneg l.le]) l.le

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
