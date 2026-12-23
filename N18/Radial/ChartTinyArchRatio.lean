import N18.Radial.ChartTinyArchFactor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval

theorem ratio_id (T : Tilt) {R : Frame} (hR : Interior R) :
    ((1-(rect T.rot R).1^2) * (1-Hats.height R^2)⁻¹) *
      sine2 (rect T.rot R).2 = 1-Phase.x R^2 := by
  have hd : 0 < 1-Hats.height R^2 := by
    nlinarith only [hR.height.1,hR.height.2]
  rw [sine2,Real.sin_sq,mul_right_comm,← div_eq_mul_inv,div_eq_iff hd.ne']
  linarith only [Cap.x_identity T R hR.height.2]

theorem angular {f z : Fast.Word} {T : Tilt} {R : Frame} (hR : Interior R)
    (hf : f.interval.Holds (rect T.rot R).1)
    (hz : z.interval.Holds (Hats.height R)) (j : Fin 3) :
    Cap.shape j (Phase.x R^2) ≤ periodic (ratios f z) j (rect T.rot R).2 := by
  have hx : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
  apply periodic_le _ hx
  let a := Fast.Word.one.sub (f.prod f)
  let b := Fast.Word.one.sub (z.prod z)
  let r := a.prod b.positive
  let y := (rect T.rot R).2
  intro h
  have hb : 0 < b.interval.a := of_decide_eq_true h
  have ha : a.interval.Holds (1-(rect T.rot R).1^2) := by
    simp only [a,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.one_ok,sq]
    exact one_ok.sub (hf.mul hf)
  have hc : b.interval.Holds (1-Hats.height R^2) := by
    simp only [b,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.one_ok,sq]
    exact one_ok.sub (hz.mul hz)
  have g := ha.mul (holds_positive hc hb)
  have h₀ : 0 ≤ sine2 y := sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right g.1 h₀
  have h₂ := mul_le_mul_of_nonneg_right g.2 h₀
  dsimp only [y] at h₁ h₂
  rw [ratio_id T hR] at h₁ h₂
  change real (min Fast.Word.unit (max 0 r.a)) * _ ≤ _ ∧ _ ≤ real (max 0 r.b) * _
  simp only [r,Fast.Word.a_ok,Fast.Word.b_ok,Fast.Word.prod_ok,Fast.Word.positive_ok,real_min,real_max,real_zero]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) h₀) ?_,
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) h₀)⟩
  rw [max_mul_of_nonneg _ _ h₀,zero_mul]
  exact max_le (sub_nonneg.mpr hx.2) h₁

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
