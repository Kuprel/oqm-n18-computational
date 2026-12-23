import N18.Radial.ChartFirstDirect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset N18.Interpolation.LabelLaw.Ball.Offers


variable {R : Type} [Fintype R] {V X Y Z : R → Axis → ℝ} {d d' e e' : ℝ}
    {H J : Axis → ℝ}

theorem charge_add : charge (X+Y) V = charge X V + charge Y V := by
  simp only [charge,Pi.add_apply,add_mul,sum_add_distrib]

theorem Receipted.zero : Receipted V 0 0 0 0 := by
  refine ⟨0,fun _ _ => le_rfl,fun _ _ => le_rfl,?_,?_⟩
  · ext i; simp [combine]
  · simp [charge]

theorem Receipted.add (h : Receipted V H d X e) (u : Receipted V J d' Y e') :
    Receipted V (H+J) (d+d') (X+Y) (e+e') := by
  obtain ⟨A,ha,hx,rfl,hc⟩ := h
  obtain ⟨B,hb,hy,rfl,ht⟩ := u
  refine ⟨A+B,fun k i => add_nonneg (ha k i) (hb k i),
    fun k i => add_le_add (hx k i) (hy k i),?_,?_⟩
  · ext i; simp only [combine,Pi.add_apply,sum_add_distrib]
  · rw [charge_add]
    linarith only [hc,ht]

theorem Receipted.mono (h : Receipted V H d X e) (u : d ≤ d') :
    Receipted V H d' X e := by
  obtain ⟨A,ha,hx,rfl,hc⟩ := h
  exact ⟨A,ha,hx,rfl,hc.trans (add_le_add u le_rfl)⟩

/-- The same receipt can be used for every selected fraction of a corner,
with the error paid once for the full support of its basis function. -/
theorem Receipted.portion (h : Receipted V H d X e) (he : 0 ≤ e)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Receipted V (fun i => t * H i) (t*d) X e := by
  obtain ⟨A,ha,hx,rfl,hc⟩ := h
  refine ⟨fun k i => t*A k i,fun k i => mul_nonneg ht.1 (ha k i),
    fun k i => (mul_le_of_le_one_left (ha k i) ht.2).trans (hx k i),?_,?_⟩
  · ext i; simp only [combine,mul_sum]
  · have f : charge (fun k i => t*A k i) V = t * charge A V := by
      simp only [charge,mul_sum,mul_assoc]
    rw [f]
    apply le_trans (mul_le_mul_of_nonneg_left hc ht.1)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left he ht.2)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
